module

public import VertexAlgebraTools.Basic.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Borcherds identity from locality

In the definition of a vertex superalgebra (`VertexAlgebraTools.Basic.Definition`) the Borcherds identity can be
replaced by the locality of the fields. This is proved here for modules over a commutative `ℚ`-algebra `𝕜`.

* `PreVertexSuperAlgebra 𝕜 V`: products `a₍ₙ₎b`, a vacuum, a translation operator and a parity with all axioms of a
  vertex superalgebra except the Borcherds identity. Instead, all `a` and `b` that are even or odd are local of some
  order `N`, that is, `(z-w)ᴺ [Y(a,z), Y(b,w)] = 0` (supercommutator).
* `ofLocality`: such data define a vertex superalgebra.
* `PreVertexSuperAlgebra.borcherds_of_locality`: the Borcherds identity for these data.

*Proof.* Locality, applied to the vacuum, gives skew symmetry (`PreVertexSuperAlgebra.skew_symmetry`). Consider the
Borcherds identity for `a`, `b` and `c`. By linearity one can assume that `c` is even or odd, like `a` and `b`. If `a`
and `c` are local of order `m ≥ 0`, then skew symmetry gives weak associativity, for all integers `n` and `k`
(`PreVertexSuperAlgebra.weak_assoc_homog`), with the binomial coefficients `C(m,j)` and `C(k,j)`:

    ∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ⱼ (-1)ʲ C(k,j) a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c),   j ≥ 0.

Let `B(m,n,k)` be the difference of the two sides of the Borcherds identity. Pascal's rule gives
`B(m,n,k+1) = B(m+1,n,k) - B(m,n+1,k)`. The difference vanishes for large `k`, because then `a₍ₖ₊ⱼ₎b = 0` and `a`, `b`
are local of order `k`. It also vanishes for large `m`, because of weak associativity and `a₍ₘ₊ⱼ₎c = 0`. If it vanishes
at `k+1` for all `m` and `n`, then `B(m,n,k) = B(m+t,n-t,k)` for all `t ≥ 0`, and this is zero for large `t`. So `B = 0`
by descending induction on `k`.

No grading is used. The converse, that the Borcherds identity implies locality, is `locality` in
`VertexAlgebraTools.Basic.Definition`. The construction of the products from generating fields is in
`VertexAlgebraTools.Basic.Reconstruction`.

*Sources.* This is Proposition 2.2.4 of H. Li, *Local systems of vertex operators, vertex superalgebras and modules*,
arXiv:hep-th/9406185. The recursion for `B(m,n,k)` is formula (24) of A. Matsuo and K. Nagatomo, *On axioms for a vertex
algebra and the locality of quantum fields*, arXiv:hep-th/9706118.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools.VertexSuperAlgebra

section OfLocality

variable {𝕜 : Type*} {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The data of a vertex superalgebra with locality in the place of the Borcherds identity. They consist of products
`a₍ₙ₎b`, a vacuum, a translation operator and a parity with all axioms of `VertexSuperAlgebra` except the Borcherds
identity. Instead, for all `a` and `b` that are even or odd there is a number `N` with
`(z-w)ᴺ [Y(a,z), Y(b,w)] = 0`, where the bracket is the supercommutator. Such data define a vertex superalgebra
(`ofLocality`). -/
structure PreVertexSuperAlgebra (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]
    [AddCommGroup V] [Module 𝕜 V] where
  proj : Parity → (V →ₗ[𝕜] V)
  proj_add : ∀ a : V, proj Parity.even a + proj Parity.odd a = a
  proj_comp : ∀ (p q : Parity) (a : V), proj p (proj q a) = if p = q then proj p a else 0
  vac : V
  proj_vac : proj Parity.even vac = vac
  T : V →ₗ[𝕜] V
  proj_T : ∀ (p : Parity) (a : V), proj p (T a) = T (proj p a)
  T_vac : T vac = 0
  prod : ℤ → V →ₗ[𝕜] V →ₗ[𝕜] V
  proj_prod : ∀ (n : ℤ) (p q : Parity) (a b : V),
    proj (p + q) (prod n (proj p a) (proj q b)) = prod n (proj p a) (proj q b)
  truncation : ∀ a b : V, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → prod n a b = 0
  vac_neg_one : ∀ b : V, prod (-1) vac b = b
  vac_prod_ne : ∀ (n : ℤ) (b : V), n ≠ -1 → prod n vac b = 0
  prod_vac_neg_one : ∀ a : V, prod (-1) a vac = a
  prod_vac_nonneg : ∀ (n : ℤ) (a : V), 0 ≤ n → prod n a vac = 0
  prod_T_left : ∀ (n : ℤ) (a b : V), prod n (T a) b = -(n : 𝕜) • prod (n - 1) a b
  T_prod : ∀ (n : ℤ) (a b : V), T (prod n a b) = prod n (T a) b + prod n a (T b)
  locality : ∀ {p q : Parity} {a b : V},
    proj p a = a → proj q b = b →
    ∃ N : ℕ, ∀ (m n : ℤ) (c : V),
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (prod (m + N - j) a (prod (n + j) b c) -
          Parity.koszulSign 𝕜 p q • prod (n + j) b (prod (m + N - j) a c)) = 0

namespace PreVertexSuperAlgebra

variable (P : PreVertexSuperAlgebra 𝕜 V)

theorem prod_neg_succ_vac (r : ℕ) (a : V) :
    P.prod (-1 - (r : ℤ)) a P.vac = invFact 𝕜 r • ((P.T)^[r]) a := by
  induction r with
  | zero => simp [P.prod_vac_neg_one]
  | succ r ih =>
    have hT := P.T_prod (-1 - (r : ℤ)) a P.vac
    rw [P.T_vac, map_zero, add_zero, P.prod_T_left] at hT
    have hidx : -1 - (r : ℤ) - 1 = -1 - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hidx] at hT
    have hcoeff : -((-1 - (r : ℤ) : ℤ) : 𝕜) = ((r + 1 : ℕ) : 𝕜) := by push_cast; ring
    rw [hcoeff, ih, map_smul, ← Function.iterate_succ_apply' P.T r a] at hT
    have hmul := congrArg (fun v : V => algebraMap ℚ 𝕜 ((r + 1 : ℚ)⁻¹) • v) hT
    simp only [smul_smul, inv_natSucc_mul_invFact, inv_natSucc_mul_natSucc, one_smul] at hmul
    exact hmul.symm

/-- The products with a derivative in the second place: `a₍ₘ₎(Tᵏb)/k! = ∑ᵢ C(m,i) T^{k-i}(a₍ₘ₋ᵢ₎b)/(k-i)!`, `0 ≤ i ≤ k`,
for all vectors `a` and `b`, all integers `m` and all `k ≥ 0`. Here `C(m,i)` is the binomial coefficient
`genChoose m i`. -/
theorem prod_iter_T_right (k : ℕ) (m : ℤ) (a b : V) :
    invFact 𝕜 k • P.prod m a ((P.T^[k]) b) =
      ∑ i ∈ Finset.range (k + 1),
        (invFact 𝕜 (k - i) * genChoose (m : 𝕜) i) • (P.T^[k - i]) (P.prod (m - i) a b) := by
  induction k generalizing b with
  | zero => simp [genChoose_zero_right]
  | succ k ih =>
    have hstep : P.prod m a ((P.T^[k + 1]) b) = P.prod m a ((P.T^[k]) (P.T b)) := by
      rw [Function.iterate_succ_apply]
    have h1 := ih (P.T b)
    rw [← hstep] at h1
    have hTb : ∀ i : ℕ, P.prod (m - i) a (P.T b) =
        P.T (P.prod (m - i) a b) + ((m - i : ℤ) : 𝕜) • P.prod (m - (i + 1 : ℕ)) a b := by
      intro i
      have ht := P.T_prod (m - i) a b
      rw [P.prod_T_left] at ht
      have heq : m - (i : ℤ) - 1 = m - ((i + 1 : ℕ) : ℤ) := by omega
      rw [heq, neg_smul] at ht
      exact eq_add_of_sub_eq' (by rw [ht]; abel)
    have hsplit :
        invFact 𝕜 k • P.prod m a ((P.T^[k + 1]) b) =
        (∑ i ∈ Finset.range (k + 1),
          (invFact 𝕜 (k - i) * genChoose (m : 𝕜) i) • (P.T^[k + 1 - i]) (P.prod (m - i) a b)) +
        (∑ i ∈ Finset.range (k + 1),
          (invFact 𝕜 (k - i) * (((i + 1 : ℕ) : 𝕜) * genChoose (m : 𝕜) (i + 1))) •
            (P.T^[k - i]) (P.prod (m - (i + 1 : ℕ)) a b)) := by
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hTb i, map_iterate_add P.T, map_iterate_smul P.T, smul_add, smul_smul]
      · congr 1
        · rw [show k + 1 - i = (k - i) + 1 by omega, Function.iterate_succ_apply]
        · congr 1
          have hgc := genChoose_succ_mul (m : 𝕜) i
          rw [Int.cast_sub, Int.cast_natCast]
          calc invFact 𝕜 (k - i) * genChoose (m : 𝕜) i * ((m : 𝕜) - (i : 𝕜))
              = invFact 𝕜 (k - i) * (((m : 𝕜) - (i : 𝕜)) * genChoose (m : 𝕜) i) := by ring
            _ = invFact 𝕜 (k - i) * (((i + 1 : ℕ) : 𝕜) * genChoose (m : 𝕜) (i + 1)) := by
                rw [hgc]
    -- Write both sums as sums over `j < k + 2`. In the second one the index is shifted by one.
    have hA :
        ∑ i ∈ Finset.range (k + 1),
          (invFact 𝕜 (k - i) * genChoose (m : 𝕜) i) • (P.T^[k + 1 - i]) (P.prod (m - i) a b) =
        ∑ j ∈ Finset.range (k + 2),
          (if j ≤ k then ((k + 1 - j : ℕ) : 𝕜) * invFact 𝕜 (k + 1 - j) * genChoose (m : 𝕜) j
           else 0) • (P.T^[k + 1 - j]) (P.prod (m - j) a b) := by
      conv_rhs =>
        rw [Finset.sum_range_succ, ite_eq_right (by omega : ¬ k + 1 ≤ k), zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjk, ↓reduceIte]
      congr 1
      have hinv := invFact_succ_mul (𝕜 := 𝕜) (k - j)
      have hidx : k - j + 1 = k + 1 - j := by omega
      rw [hidx] at hinv
      rw [hinv]
    have hB :
        ∑ i ∈ Finset.range (k + 1),
          (invFact 𝕜 (k - i) * (((i + 1 : ℕ) : 𝕜) * genChoose (m : 𝕜) (i + 1))) •
            (P.T^[k - i]) (P.prod (m - (i + 1 : ℕ)) a b) =
        ∑ j ∈ Finset.range (k + 2),
          ((j : 𝕜) * invFact 𝕜 (k + 1 - j) * genChoose (m : 𝕜) j) •
            (P.T^[k + 1 - j]) (P.prod (m - j) a b) := by
      conv_rhs =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : k + 1 - (i + 1) = k - i := by omega
      rw [hidx]
      congr 1
      ring
    rw [hA, hB, ← Finset.sum_add_distrib] at hsplit
    have hcomb :
        invFact 𝕜 k • P.prod m a ((P.T^[k + 1]) b) =
        ∑ j ∈ Finset.range (k + 2),
          (((k + 1 : ℕ) : 𝕜) * (invFact 𝕜 (k + 1 - j) * genChoose (m : 𝕜) j)) •
            (P.T^[k + 1 - j]) (P.prod (m - j) a b) := by
      rw [hsplit]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← add_smul]
      congr 1
      have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hle : j ≤ k
      · simp only [hle, ↓reduceIte]
        rw [Nat.cast_sub hjk]
        ring
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        rw [ite_eq_right (by omega), zero_add]
        ring
    have hmul := congrArg (fun v : V => algebraMap ℚ 𝕜 ((k + 1 : ℚ)⁻¹) • v) hcomb
    rw [smul_smul, inv_natSucc_mul_invFact, Finset.smul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← mul_assoc, inv_natSucc_mul_natSucc, one_mul]
where
  map_iterate_add (f : V →ₗ[𝕜] V) : ∀ (r : ℕ) (x y : V), (f^[r]) (x + y) = (f^[r]) x + (f^[r]) y
    | 0, _, _ => rfl
    | r + 1, x, y => by simp only [Function.iterate_succ_apply', map_iterate_add f r x y, map_add]
  map_iterate_smul (f : V →ₗ[𝕜] V) : ∀ (r : ℕ) (c : 𝕜) (x : V), (f^[r]) (c • x) = c • (f^[r]) x
    | 0, _, _ => rfl
    | r + 1, c, x => by simp only [Function.iterate_succ_apply', map_iterate_smul f r c x, map_smul]

/-- Locality of order `N` implies locality of every order `M ≥ N`. Here `a` and `b` are called local of order `N` for
the parities `p` and `q` if `(z-w)ᴺ (Y(a,z)Y(b,w) - (-1)^{pq} Y(b,w)Y(a,z)) = 0`. -/
theorem locality_mono {p q : Parity} {a b : V} {N M : ℕ} (hNM : N ≤ M)
    (hloc : ∀ (m n : ℤ) (c : V),
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (P.prod (m + N - j) a (P.prod (n + j) b c) -
          Parity.koszulSign 𝕜 p q • P.prod (n + j) b (P.prod (m + N - j) a c)) = 0) :
    ∀ (m n : ℤ) (c : V),
      ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        (P.prod (m + M - j) a (P.prod (n + j) b c) -
          Parity.koszulSign 𝕜 p q • P.prod (n + j) b (P.prod (m + M - j) a c)) = 0 := by
  induction M, hNM using Nat.le_induction with
  | base => exact hloc
  | succ M _ ih =>
    intro m n c
    let F : ℤ → ℤ → V := fun u v =>
      P.prod u a (P.prod v b c) - Parity.koszulSign 𝕜 p q • P.prod v b (P.prod u a c)
    have h1 := ih (m + 1) n c
    have h2 := ih m (n + 1) c
    have hdiff : (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        F (m + 1 + M - j) (n + j)) -
      (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        F (m + M - j) (n + 1 + j)) = 0 := by
      rw [h1, h2, sub_self]
    rw [← hdiff]
    -- In the sum for `M + 1` take out the term with `j = 0`, and use Pascal's rule `C(M+1,j+1) = C(M,j) + C(M,j+1)`.
    have hL :
        ∑ j ∈ Finset.range (M + 2), ((-1 : 𝕜) ^ j * (Nat.choose (M + 1) j : 𝕜)) •
          F (m + (M + 1 : ℕ) - j) (n + j) =
        F (m + (M + 1 : ℕ)) n +
          ∑ j ∈ Finset.range (M + 1),
            ((-1 : 𝕜) ^ (j + 1) * ((Nat.choose M j : 𝕜) + (Nat.choose M (j + 1) : 𝕜))) •
              F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have hR1 :
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          F (m + 1 + M - j) (n + j) =
        F (m + (M + 1 : ℕ)) n +
          ∑ j ∈ Finset.range (M + 1),
            ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M (j + 1) : 𝕜)) •
              F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [Finset.sum_range_succ', add_comm]
      have htop : ((-1 : 𝕜) ^ (M + 1) * (Nat.choose M (M + 1) : 𝕜)) •
          F (m + (M + 1 : ℕ) - (M + 1 : ℕ)) (n + (M + 1 : ℕ)) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero, mul_zero, zero_smul]
      rw [Finset.sum_range_succ, htop, add_zero]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      congr 1
      · congr 1; omega
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; omega
    have hR2 :
        -(∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          F (m + M - j) (n + 1 + j)) =
        ∑ j ∈ Finset.range (M + 1),
          ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M j : 𝕜)) •
            F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul, pow_succ]
      congr 1
      · ring
      · congr 1 <;> omega
    change ∑ j ∈ Finset.range (M + 2), ((-1 : 𝕜) ^ j * (Nat.choose (M + 1) j : 𝕜)) •
      F (m + (M + 1 : ℕ) - j) (n + j) = _
    rw [hL, sub_eq_add_neg, hR1, hR2, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    ring

/-- Locality implies skew symmetry. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`, then for all
integers `n`

    a₍ₙ₎b = (-1)^{|a||b|} ∑ᵣ (-1)^{n+1+r} Tʳ(b₍ₙ₊ᵣ₎a)/r!,   r ≥ 0.

The sum is finite. The proof applies the locality of `a` and `b` to the vacuum. -/
theorem skew_symmetry {p q : Parity} {a b : V} (n : ℤ)
    (ha : P.proj p a = a) (hb : P.proj q b = b) :
    P.prod n a b =
      Parity.koszulSign 𝕜 p q •
        finiteSum (fun r =>
          (intSign 𝕜 (n + 1 + r) * invFact 𝕜 r) • (P.T^[r]) (P.prod (n + r) b a)) := by
  obtain ⟨N₁, hloc₁⟩ := P.locality ha hb
  obtain ⟨N₂, htrunc⟩ := P.truncation b a
  let N : ℕ := max (max N₁ N₂) (Int.toNat (max (n + 1) 0))
  have hloc := P.locality_mono (M := N) (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hloc₁
  have hloc_spec := hloc (n - N) (-1) P.vac
  -- The sum of the terms with `a₍ₙ₋ⱼ₎(b₍₋₁₊ⱼ₎|0⟩)` is `a₍ₙ₎b`, because `b₍₋₁₊ⱼ₎|0⟩ = 0` for `j ≥ 1`.
  have hLHS :
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        P.prod (n - N + N - j) a (P.prod (-1 + j) b P.vac) = P.prod n a b := by
    rw [Finset.sum_eq_single 0]
    · simp [P.prod_vac_neg_one]
    · intro j _ hj0
      rw [P.prod_vac_nonneg (-1 + (j : ℤ)) b (by omega), map_zero, smul_zero]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.succ_pos N))
  simp only [smul_sub, Finset.sum_sub_distrib] at hloc_spec
  rw [hLHS] at hloc_spec
  have heq : P.prod n a b =
      Parity.koszulSign 𝕜 p q •
        ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          P.prod (-1 + j) b (P.prod (n - j) a P.vac) := by
    have hsub := sub_eq_zero.mp hloc_spec
    rw [hsub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm, show n - (N : ℤ) + (N : ℤ) - (j : ℤ) = n - (j : ℤ) by omega]
  rw [heq]
  congr 1
  -- Rewrite the terms of the sum over `j` with `prod_neg_succ_vac` and `prod_iter_T_right`.
  have hterm : ∀ j ∈ Finset.range (N + 1),
      ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • P.prod (-1 + j) b (P.prod (n - j) a P.vac) =
      if n - (j : ℤ) ≤ -1 then
        ∑ r ∈ Finset.range (Int.toNat (-1 - (n - (j : ℤ))) + 1),
          ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
            genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat (-1 - (n - (j : ℤ))) - r) *
            invFact 𝕜 r) • (P.T^[r]) (P.prod (n + r) b a)
      else 0 := by
    intro j _
    by_cases hle : n - (j : ℤ) ≤ -1
    · simp only [hle, ↓reduceIte]
      let k : ℕ := Int.toNat (-1 - (n - (j : ℤ)))
      have hk : n - (j : ℤ) = -1 - (k : ℤ) := by omega
      rw [hk, P.prod_neg_succ_vac k a, map_smul, P.prod_iter_T_right k (-1 + j) b a, Finset.smul_sum]
      have hk' : Int.toNat (-1 - (-1 - (k : ℤ))) = k := by omega
      rw [hk']
      -- Replace the summation index `i` by `r = k - i`.
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hidx1 : k + 1 - 1 - r = k - r := by omega
      have hidx2 : k - (k - r) = r := by omega
      have hidx3 : -1 + (j : ℤ) - ((k - r : ℕ) : ℤ) = n + (r : ℤ) := by omega
      rw [hidx1, hidx2, hidx3, smul_smul]
      congr 1; ring
    · rw [ite_eq_right hle, P.prod_vac_nonneg (n - (j : ℤ)) a (by omega), map_zero, smul_zero]
  -- The terms with `r ≥ Rmax` are zero, because then `n + r ≥ N` and `b₍ₙ₊ᵣ₎a = 0`.
  let Rmax : ℕ := Int.toNat (max ((N : ℤ) - n) 0) + 1
  have htruncR : ∀ r : ℕ, Rmax ≤ r →
      (intSign 𝕜 (n + 1 + r) * invFact 𝕜 r) • (P.T^[r]) (P.prod (n + r) b a) = 0 := by
    intro r hr
    have hnr : (N₂ : ℤ) ≤ n + (r : ℤ) := by omega
    rw [htrunc (n + r) hnr, map_iterate_zero P.T r, smul_zero]
  rw [finiteSum_eq_sum_range htruncR]
  -- Write every term as a sum over `r < Rmax`, and exchange the two sums.
  have hexpand : ∀ j ∈ Finset.range (N + 1),
      ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • P.prod (-1 + j) b (P.prod (n - j) a P.vac) =
      ∑ r ∈ Finset.range Rmax,
        (if (j : ℤ) ≥ n + 1 + (r : ℤ) then
          ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
            genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat ((j : ℤ) - (n + 1 + (r : ℤ)))) *
            invFact 𝕜 r)
         else 0) • (P.T^[r]) (P.prod (n + r) b a) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hterm j hj]
    by_cases hle : n - (j : ℤ) ≤ -1
    · simp only [hle, ↓reduceIte]
      let k : ℕ := Int.toNat (-1 - (n - (j : ℤ)))
      have hkR : k + 1 ≤ Rmax := by omega
      symm
      rw [← Finset.sum_subset (Finset.range_mono hkR)]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hjge : (j : ℤ) ≥ n + 1 + (r : ℤ) := by omega
        simp only [hjge, ↓reduceIte]
        rw [show Int.toNat ((j : ℤ) - (n + 1 + (r : ℤ))) = Int.toNat (-1 - (n - (j : ℤ))) - r by omega]
      · intro r _ hr
        have hrk : k < r := by simp only [Finset.mem_range] at hr; omega
        rw [ite_eq_right (by omega), zero_smul]
    · rw [ite_eq_right hle]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (by omega), zero_smul]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_smul]
  by_cases hzero : P.prod (n + r) b a = 0
  · rw [hzero, map_iterate_zero P.T r, smul_zero, smul_zero]
  · have hnr : n + (r : ℤ) < (N₂ : ℤ) := by
      by_contra hge
      exact hzero (htrunc (n + r) (by omega))
    have hMN : n + 1 + (r : ℤ) ≤ (N : ℤ) := by omega
    congr 1
    -- Take out the factor `1/r!`. It remains to compute the sum over `j`.
    have hfac :
        ∑ j ∈ Finset.range (N + 1),
          (if (j : ℤ) ≥ n + 1 + (r : ℤ) then
            ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
              genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat ((j : ℤ) - (n + 1 + (r : ℤ)))) *
              invFact 𝕜 r)
           else 0) =
        (∑ j ∈ Finset.range (N + 1),
          if (j : ℤ) ≥ n + 1 + (r : ℤ) then
            (-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
              genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat ((j : ℤ) - (n + 1 + (r : ℤ))))
          else 0) * invFact 𝕜 r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hfac]
    congr 1
    -- There are two cases: `n + 1 + r ≥ 1` and `n + 1 + r ≤ 0`.
    by_cases hMpos : 1 ≤ n + 1 + (r : ℤ)
    · lift (n + 1 + (r : ℤ)) to ℕ using (by omega) with M hM
      have hM1 : 1 ≤ M := by omega
      have hMleN : M ≤ N := by omega
      -- In the first case let `M = n + 1 + r`. The terms with `j < M` are zero, so `j = M + i` with `0 ≤ i ≤ N - M`.
      have hreindex :
          ∑ j ∈ Finset.range (N + 1),
            (if (j : ℤ) ≥ (M : ℤ) then
              (-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
                genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat ((j : ℤ) - (M : ℤ)))
            else 0) =
          (-1 : 𝕜) ^ M * ∑ i ∈ Finset.range (N - M + 1),
            (-1 : 𝕜) ^ i * (Nat.choose N (M + i) : 𝕜) * genChoose ((M - 1 + i : ℕ) : 𝕜) i := by
        rw [Finset.mul_sum]
        let emb : ℕ ↪ ℕ := ⟨fun x => M + x, fun _ _ h => Nat.add_left_cancel h⟩
        have hemb : ∀ x : ℕ, emb x = M + x := fun _ => rfl
        have hpart : Finset.range (N + 1) =
            Finset.range M ∪ (Finset.range (N - M + 1)).map emb := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, hemb]
          constructor
          · intro hj
            by_cases hlt : j < M
            · exact Or.inl hlt
            · exact Or.inr ⟨j - M, by omega, by omega⟩
          · rintro (hlt | ⟨i, hi, rfl⟩) <;> omega
        rw [hpart, Finset.sum_union]
        · have hzero1 : ∑ j ∈ Finset.range M,
              (if (j : ℤ) ≥ (M : ℤ) then
                (-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜) *
                  genChoose ((-1 + (j : ℤ) : ℤ) : 𝕜) (Int.toNat ((j : ℤ) - (M : ℤ)))
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hlt : j < M := Finset.mem_range.mp hj
            exact ite_eq_right (by omega)
          rw [hzero1, zero_add, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hemb]
          have hge : ((M + i : ℕ) : ℤ) ≥ (M : ℤ) := by omega
          simp only [hge, ↓reduceIte]
          have hsub : Int.toNat (((M + i : ℕ) : ℤ) - (M : ℤ)) = i := by omega
          have harg : ((-1 + ((M + i : ℕ) : ℤ) : ℤ) : 𝕜) = ((M - 1 + i : ℕ) : 𝕜) := by
            push_cast
            rw [Nat.cast_sub hM1, Nat.cast_one]
            ring
          rw [hsub, harg, pow_add]
          ring
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_range, Finset.mem_map, hemb] at hj1 hj2
          rcases hj2 with ⟨i, _, rfl⟩
          omega
      rw [hreindex, skew_binom_sum_pos N M hM1 hMleN, mul_one, ← intSign_natCast, hM]
    · -- In the second case let `p = -(n + 1 + r)`. Only the term with `j = 0` is not zero.
      let p : ℕ := Int.toNat (-(n + 1 + (r : ℤ)))
      have hp : n + 1 + (r : ℤ) = -(p : ℤ) := by omega
      rw [hp]
      rw [Finset.sum_eq_single 0]
      · have hge0 : ((0 : ℕ) : ℤ) ≥ -(p : ℤ) := by omega
        simp only [hge0, ↓reduceIte]
        rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
          Nat.cast_zero, add_zero, show Int.toNat (0 - -(p : ℤ)) = p by omega,
          Int.cast_neg, Int.cast_one, genChoose_neg_one, ← intSign_natCast, intSign_neg]
      · intro j _ hj0
        have hgej : (j : ℤ) ≥ -(p : ℤ) := by omega
        simp only [hgej, ↓reduceIte]
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have harg : ((-1 + (j : ℤ) : ℤ) : 𝕜) = ((j - 1 : ℕ) : 𝕜) := by
          push_cast
          rw [Nat.cast_sub hj1, Nat.cast_one]
          ring
        have hidx : Int.toNat ((j : ℤ) - -(p : ℤ)) = j + p := by omega
        rw [harg, hidx, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega : j - 1 < j + p),
          Nat.cast_zero, mul_zero]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.succ_pos N))
where
  map_iterate_zero (f : V →ₗ[𝕜] V) : ∀ r : ℕ, (f^[r]) 0 = 0
    | 0 => rfl
    | r + 1 => by simp only [Function.iterate_succ_apply', map_iterate_zero f r, map_zero]

/-- Weak associativity. Let `a`, `b` and `c` be even or odd, and let `a` and `c` be local of order `m ≥ 0`. Then for all
integers `n` and `k`

    ∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ⱼ (-1)ʲ C(k,j) a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c),   j ≥ 0.

Both sums are finite, and `C(m,j)` is the binomial coefficient `genChoose m j`. The proof uses skew symmetry
(`PreVertexSuperAlgebra.skew_symmetry`). -/
theorem weak_assoc_homog {p q r : Parity} {a b c : V}
    (ha : P.proj p a = a) (hb : P.proj q b = b) (hc : P.proj r c = c)
    {m : ℕ} (hloc : ∀ (u v : ℤ) (x : V),
      ∑ j ∈ Finset.range (m + 1), ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) •
        (P.prod (u + m - j) a (P.prod (v + j) c x) -
          Parity.koszulSign 𝕜 p r • P.prod (v + j) c (P.prod (u + m - j) a x)) = 0)
    (n k : ℤ) :
    finiteSum (fun j => genChoose ((m : ℤ) : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b) c) =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      P.prod (m + k - j) a (P.prod (n + j) b c)) := by
  have hL_range :
      finiteSum (fun j => genChoose ((m : ℤ) : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b) c) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : 𝕜) • P.prod (m + n - j) (P.prod (k + j) a b) c := by
    rw [finiteSum_eq_sum_range (N := m + 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_natCast, genChoose_natCast]
    · intro j hj
      rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, zero_smul]
  rw [hL_range]
  -- Choose bounds for the indices such that all sums become sums over finite sets.
  obtain ⟨Nbc, hNbc⟩ := P.truncation b c
  obtain ⟨Ncb, hNcb⟩ := P.truncation c b
  let Imax : ℕ := Int.toNat (max ((Ncb : ℤ) - n) 0) + 1
  let Smax : ℕ := max Imax (m + 1)
  let Jmax : ℕ := max (Int.toNat (max ((Nbc : ℤ) - n) 0) + 1) Smax
  have hImax_lhs : ∃ I₁ : ℕ, ∀ j ∈ Finset.range (m + 1), ∀ i : ℕ, I₁ ≤ i →
      P.prod (m + n - j + i) c (P.prod (k + j) a b) = 0 := by
    choose f hf using fun j : Fin (m + 1) => P.truncation c (P.prod (k + (j : ℕ)) a b)
    let B := (Finset.univ : Finset (Fin (m + 1))).sup f
    refine ⟨Int.toNat (max ((B : ℤ) - n) 0) + 1, fun j hj i hi => ?_⟩
    have hjlt : j < m + 1 := Finset.mem_range.mp hj
    apply hf ⟨j, hjlt⟩
    have hle : f ⟨j, hjlt⟩ ≤ B := Finset.le_sup (f := f) (Finset.mem_univ (⟨j, hjlt⟩ : Fin (m + 1)))
    omega
  obtain ⟨I₁, hI₁⟩ := hImax_lhs
  let I : ℕ := max I₁ Smax
  -- For the left side apply `skew_symmetry` to `a₍ₖ₊ⱼ₎b` and `c`, and then the locality of `a` and `c`.
  have hLHS_skew :
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : 𝕜) • P.prod (m + n - j) (P.prod (k + j) a b) c =
      Parity.koszulSign 𝕜 q r •
        ∑ i ∈ Finset.range I,
          (intSign 𝕜 (n + 1 + i) * invFact 𝕜 i) • (P.T^[i]) (
            ∑ j ∈ Finset.range (m + 1), ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) •
              P.prod (m + k - j) a (P.prod (n + i + j) c b)) := by
    have hstep1 : ∀ j ∈ Finset.range (m + 1),
        (Nat.choose m j : 𝕜) • P.prod (m + n - j) (P.prod (k + j) a b) c =
        ∑ i ∈ Finset.range I,
          (Parity.koszulSign 𝕜 (p + q) r * (Nat.choose m j : 𝕜) *
            intSign 𝕜 (m + n - j + 1 + i) * invFact 𝕜 i) •
            (P.T^[i]) (P.prod (m + n - j + i) c (P.prod (k + j) a b)) := by
      intro j hj
      have hab : P.proj (p + q) (P.prod (k + j) a b) = P.prod (k + j) a b := by
        conv_lhs => rw [← ha, ← hb]
        rw [P.proj_prod, ha, hb]
      rw [P.skew_symmetry (m + n - j) hab hc,
        finiteSum_eq_sum_range (N := I) (fun i hi => by
          rw [hI₁ j hj i (le_trans (le_max_left _ _) hi), map_iterate_zero P.T i, smul_zero]),
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_iterate_sum P.T i, Finset.smul_sum, Finset.smul_sum]
    have hloc_ac := hloc k (n + i) b
    simp only [smul_sub, Finset.sum_sub_distrib] at hloc_ac
    have hloc_eq := sub_eq_zero.mp hloc_ac
    have hrev :
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) •
            (Parity.koszulSign 𝕜 p r • P.prod (n + i + j) c (P.prod (k + m - j) a b)) =
        ((-1 : 𝕜) ^ m * Parity.koszulSign 𝕜 p r) •
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) •
              P.prod (m + n - j + i) c (P.prod (k + j) a b) := by
      rw [← Finset.sum_range_reflect, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hidx : m + 1 - 1 - j = m - j := by omega
      rw [hidx, Nat.choose_symm hjm, smul_smul, smul_smul]
      have hpow : (-1 : 𝕜) ^ (m - j) = (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ j := by
        rw [← pow_add, show m + j = (m - j) + 2 * j by omega, pow_add, pow_mul]
        norm_num
      have hsc : (-1 : 𝕜) ^ (m - j) * (Nat.choose m j : 𝕜) * Parity.koszulSign 𝕜 p r =
          (-1 : 𝕜) ^ m * Parity.koszulSign 𝕜 p r * ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) := by
        rw [hpow]; ring
      rw [hsc, show n + (i : ℤ) + ((m - j : ℕ) : ℤ) = m + n - (j : ℤ) + (i : ℤ) by omega,
        show k + (m : ℤ) - ((m - j : ℕ) : ℤ) = k + (j : ℤ) by omega]
    rw [hrev] at hloc_eq
    have hTsum :
        ∑ j ∈ Finset.range (m + 1),
          (Parity.koszulSign 𝕜 (p + q) r * (Nat.choose m j : 𝕜) *
            intSign 𝕜 (m + n - j + 1 + i) * invFact 𝕜 i) •
            (P.T^[i]) (P.prod (m + n - j + i) c (P.prod (k + j) a b)) =
        (Parity.koszulSign 𝕜 q r * intSign 𝕜 (n + 1 + i) * invFact 𝕜 i) •
          (P.T^[i]) (
            ((-1 : 𝕜) ^ m * Parity.koszulSign 𝕜 p r) •
              ∑ j ∈ Finset.range (m + 1),
                ((-1 : 𝕜) ^ j * (Nat.choose m j : 𝕜)) •
                  P.prod (m + n - j + i) c (P.prod (k + j) a b)) := by
      rw [map_iterate_smul P.T, map_iterate_sum P.T i, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_iterate_smul P.T, smul_smul, smul_smul]
      congr 1
      rw [Parity.koszulSign_add_left,
        show m + n - (j : ℤ) + 1 + (i : ℤ) = (m : ℤ) + (n + 1 + (i : ℤ)) - (j : ℤ) by omega,
        intSign_sub, intSign_add, intSign_natCast, intSign_natCast]
      ring
    rw [hTsum, ← hloc_eq, map_iterate_sum P.T i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_iterate_smul P.T, smul_smul]
    congr 1
    · ring
    · rw [show k + (m : ℤ) - (j : ℤ) = (m : ℤ) + k - (j : ℤ) by omega]
  -- The right side is a sum over `j < Jmax`. Apply `skew_symmetry` to `b` and `c`, and then `prod_iter_T_right`.
  have hRHS_range :
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        P.prod (m + k - j) a (P.prod (n + j) b c)) =
      ∑ j ∈ Finset.range Jmax, ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        P.prod (m + k - j) a (P.prod (n + j) b c) := by
    apply finiteSum_eq_sum_range
    intro j hj
    rw [hNbc (n + j) (by omega), map_zero, smul_zero]
  rw [hLHS_skew, hRHS_range]
  have hRHS_expand : ∀ j ∈ Finset.range Jmax,
      ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) • P.prod (m + k - j) a (P.prod (n + j) b c) =
      Parity.koszulSign 𝕜 q r •
        ∑ i ∈ Finset.range I,
          (intSign 𝕜 (n + 1 + i) * invFact 𝕜 i) • (P.T^[i]) (
            ∑ s ∈ Finset.range Smax,
              (if j ≤ s then
                ((-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j *
                  genChoose ((m + k - j : ℤ) : 𝕜) (s - j))
               else 0) • P.prod (m + k - s) a (P.prod (n + i + s) c b)) := by
    intro j _
    rw [P.skew_symmetry (n + j) hb hc,
      finiteSum_eq_sum_range (N := Imax) (fun l hl => by
        rw [hNcb (n + j + l) (by omega), map_iterate_zero P.T l, smul_zero]),
      map_smul, map_sum, smul_comm, Finset.smul_sum]
    congr 1
    have hlstep : ∀ l ∈ Finset.range Imax,
        ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          P.prod (m + k - j) a ((intSign 𝕜 (n + j + 1 + l) * invFact 𝕜 l) •
            (P.T^[l]) (P.prod (n + j + l) c b)) =
        ∑ t ∈ Finset.range (l + 1),
          (intSign 𝕜 (n + 1 + ((l - t : ℕ) : ℤ)) * invFact 𝕜 (l - t)) • (P.T^[l - t]) (
            ((-1 : 𝕜) ^ t * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) t) •
              P.prod (m + k - (j + t : ℕ)) a (P.prod (n + (l - t : ℕ) + (j + t : ℕ)) c b)) := by
      intro l _
      rw [map_smul, smul_smul,
        show (-1 : 𝕜) ^ j * genChoose (k : 𝕜) j * (intSign 𝕜 (n + j + 1 + l) * invFact 𝕜 l) =
          ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j * intSign 𝕜 (n + j + 1 + l)) * invFact 𝕜 l by ring,
        ← smul_smul, P.prod_iter_T_right l (m + k - j) a (P.prod (n + j + l) c b), Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htl : t ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [map_iterate_smul P.T, smul_smul, smul_smul]
      have hsign : (-1 : 𝕜) ^ j * genChoose (k : 𝕜) j * intSign 𝕜 (n + j + 1 + l) *
          (invFact 𝕜 (l - t) * genChoose ((m + k - j : ℤ) : 𝕜) t) =
          intSign 𝕜 (n + 1 + ((l - t : ℕ) : ℤ)) * invFact 𝕜 (l - t) *
            ((-1 : 𝕜) ^ t * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) t) := by
        have h1 : n + (j : ℤ) + 1 + (l : ℤ) = (n + 1 + ((l - t : ℕ) : ℤ)) + (j : ℤ) + (t : ℤ) := by
          omega
        rw [h1, intSign_add, intSign_add, intSign_natCast, intSign_natCast]
        have hsq : (-1 : 𝕜) ^ j * (-1 : 𝕜) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : 𝕜) ^ j * genChoose (k : 𝕜) j *
              (intSign 𝕜 (n + 1 + ((l - t : ℕ) : ℤ)) * (-1 : 𝕜) ^ j * (-1 : 𝕜) ^ t) *
              (invFact 𝕜 (l - t) * genChoose ((m + k - j : ℤ) : 𝕜) t)
            = ((-1 : 𝕜) ^ j * (-1 : 𝕜) ^ j) *
                (intSign 𝕜 (n + 1 + ((l - t : ℕ) : ℤ)) * invFact 𝕜 (l - t) *
                  ((-1 : 𝕜) ^ t * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) t)) := by
              ring
          _ = _ := by rw [hsq, one_mul]
      rw [hsign, show (m : ℤ) + k - (j : ℤ) - (t : ℤ) = (m : ℤ) + k - ((j + t : ℕ) : ℤ) by omega,
        show n + (j : ℤ) + (l : ℤ) = n + ((l - t : ℕ) : ℤ) + ((j + t : ℕ) : ℤ) by omega]
    rw [Finset.sum_congr rfl hlstep]
    let F : ℕ → ℕ → V := fun i s =>
      (intSign 𝕜 (n + 1 + i) * invFact 𝕜 i) • (P.T^[i]) (
        (if j ≤ s then
          ((-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j *
            genChoose ((m + k - j : ℤ) : 𝕜) (s - j))
         else 0) • P.prod (m + k - s) a (P.prod (n + i + s) c b))
    have hRHS_F :
        ∑ i ∈ Finset.range I,
          (intSign 𝕜 (n + 1 + i) * invFact 𝕜 i) • (P.T^[i]) (
            ∑ s ∈ Finset.range Smax,
              (if j ≤ s then
                ((-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j *
                  genChoose ((m + k - j : ℤ) : 𝕜) (s - j))
               else 0) • P.prod (m + k - s) a (P.prod (n + i + s) c b)) =
        ∑ p ∈ Finset.range I ×ˢ Finset.range Smax, F p.1 p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_iterate_sum P.T i, Finset.smul_sum]
    rw [hRHS_F]
    -- The terms with indices outside of `S1` and `S2` are zero. The map `(l, t) ↦ (l - t, j + t)` is a bijection from
    -- `S1` to `S2`.
    let S1 := ((Finset.range Imax).sigma fun l => Finset.range (l + 1)).filter
      (fun x => j + x.2 < Smax)
    let S2 := (Finset.range I ×ˢ Finset.range Smax).filter
      (fun p => j ≤ p.2 ∧ p.1 + (p.2 - j) < Imax)
    have hS1_eq :
        ∑ l ∈ Finset.range Imax, ∑ t ∈ Finset.range (l + 1),
          (intSign 𝕜 (n + 1 + ((l - t : ℕ) : ℤ)) * invFact 𝕜 (l - t)) • (P.T^[l - t]) (
            ((-1 : 𝕜) ^ t * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) t) •
              P.prod (m + k - (j + t : ℕ)) a (P.prod (n + (l - t : ℕ) + (j + t : ℕ)) c b)) =
        ∑ x ∈ S1,
          (intSign 𝕜 (n + 1 + ((x.1 - x.2 : ℕ) : ℤ)) * invFact 𝕜 (x.1 - x.2)) • (P.T^[x.1 - x.2]) (
            ((-1 : 𝕜) ^ x.2 * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) x.2) •
              P.prod (m + k - (j + x.2 : ℕ)) a (P.prod (n + (x.1 - x.2 : ℕ) + (j + x.2 : ℕ)) c b)) := by
      rw [Finset.sum_sigma']
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxS1
      simp only [Finset.mem_filter, not_and] at hxS1
      have hge : Smax ≤ j + x.2 := by have := hxS1 hx; omega
      rw [hNcb (n + (x.1 - x.2 : ℕ) + (j + x.2 : ℕ)) (by omega), map_zero, smul_zero,
        map_iterate_zero P.T, smul_zero]
    have hS2_eq :
        ∑ p ∈ Finset.range I ×ˢ Finset.range Smax, F p.1 p.2 =
        ∑ p ∈ S2, F p.1 p.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpS2
      simp only [Finset.mem_filter, not_and] at hpS2
      by_cases hjs : j ≤ p.2
      · have hge : Imax ≤ p.1 + (p.2 - j) := by
          have := hpS2 hp
          omega
        simp only [F]
        rw [hNcb (n + p.1 + p.2) (by omega), map_zero, smul_zero, map_iterate_zero P.T, smul_zero]
      · simp only [F, ite_eq_right hjs, zero_smul, map_iterate_zero P.T, smul_zero]
    rw [hS1_eq, hS2_eq]
    refine Finset.sum_nbij' (fun x => (x.1 - x.2, j + x.2))
      (fun p => ⟨p.1 + (p.2 - j), p.2 - j⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S1, S2, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_product] at hx ⊢
      refine ⟨⟨by omega, hx.2⟩, by omega, by omega⟩
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.2.2, by omega⟩, by omega⟩
    · intro x hx
      cases x with
      | mk x1 x2 =>
        simp only [S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, by omega⟩
    · intro p hp
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      ext <;> dsimp <;> omega
    · intro x _
      simp only [F, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  -- Exchange the sum over `j` with the sums over `i` and `s`.
  rw [Finset.sum_congr rfl hRHS_expand, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← map_iterate_sum P.T i]
  congr 2
  rw [Finset.sum_comm]
  -- By `weak_assoc_binom_sum` the sum over `j` has the factor `C(m,s)`. So only the terms with `s ≤ m` remain.
  have hs_eval : ∀ s ∈ Finset.range Smax,
      (∑ j ∈ Finset.range Jmax,
        (if j ≤ s then
          ((-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j *
            genChoose ((m + k - j : ℤ) : 𝕜) (s - j))
         else 0) • P.prod (m + k - s) a (P.prod (n + i + s) c b)) =
      ((-1 : 𝕜) ^ s * genChoose (m : 𝕜) s) • P.prod (m + k - s) a (P.prod (n + i + s) c b) := by
    intro s hs
    have hsS : s < Smax := Finset.mem_range.mp hs
    rw [← Finset.sum_smul]
    congr 1
    have htruncJ :
        ∑ j ∈ Finset.range Jmax,
          (if j ≤ s then
            (-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j * genChoose ((m + k - j : ℤ) : 𝕜) (s - j)
           else 0) =
        ∑ j ∈ Finset.range (s + 1),
          (-1 : 𝕜) ^ (s - j) * genChoose (k : 𝕜) j * genChoose ((m : 𝕜) + (k : 𝕜) - (j : 𝕜)) (s - j) := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ Jmax))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [hjs, ↓reduceIte]
        push_cast; rfl
      · intro j _ hj
        have hgt : s < j := by simp only [Finset.mem_range] at hj; omega
        exact ite_eq_right (by omega)
    rw [htruncJ, weak_assoc_binom_sum]
  rw [Finset.sum_congr rfl hs_eval]
  simp_rw [genChoose_natCast]
  apply Finset.sum_subset (Finset.range_mono (le_max_right Imax (m + 1)))
  intro s _ hs
  have hgt : m < s := by simp only [Finset.mem_range] at hs; omega
  rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_smul]
where
  map_iterate_zero (f : V →ₗ[𝕜] V) : ∀ r : ℕ, (f^[r]) 0 = 0
    | 0 => rfl
    | r + 1 => by simp only [Function.iterate_succ_apply', map_iterate_zero f r, map_zero]
  map_iterate_sum (f : V →ₗ[𝕜] V) : ∀ (r : ℕ) (s : Finset ℕ) (g : ℕ → V),
      (f^[r]) (∑ x ∈ s, g x) = ∑ x ∈ s, (f^[r]) (g x)
    | 0, _, _ => rfl
    | r + 1, s, g => by simp only [Function.iterate_succ_apply', map_iterate_sum f r s g, map_sum]
  map_iterate_smul (f : V →ₗ[𝕜] V) : ∀ (r : ℕ) (c : 𝕜) (x : V), (f^[r]) (c • x) = c • (f^[r]) x
    | 0, _, _ => rfl
    | r + 1, c, x => by simp only [Function.iterate_succ_apply', map_iterate_smul f r c x, map_smul]

/-- The Borcherds identity for data with locality. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`,
then for all vectors `c` and all integers `m`, `n` and `k`

    ∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^{k+|a||b|} b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)),   j ≥ 0.

The proof uses the relation `B(m,n,k+1) = B(m+1,n,k) - B(m,n+1,k)` for the difference `B(m,n,k)` of the two sides. -/
theorem borcherds_of_locality {p q : Parity} {a b : V} (c : V) (m n k : ℤ)
    (ha : P.proj p a = a) (hb : P.proj q b = b) :
    finiteSum (fun j => genChoose (m : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b) c) =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      (P.prod (m + k - j) a (P.prod (n + j) b c) -
        (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • P.prod (n + k - j) b (P.prod (m + j) a c))) := by
  -- By linearity one can assume that `c` is even or odd, because `c = proj even c + proj odd c`.
  suffices hhom : ∀ {r : Parity} {c' : V} (m' n' k' : ℤ), P.proj r c' = c' →
      finiteSum (fun j => genChoose (m' : 𝕜) j • P.prod (m' + n' - j) (P.prod (k' + j) a b) c') -
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k' : 𝕜) j) •
        (P.prod (m' + k' - j) a (P.prod (n' + j) b c') -
          (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • P.prod (n' + k' - j) b (P.prod (m' + j) a c'))) = 0 by
    have hsplit : c = P.proj Parity.even c + P.proj Parity.odd c := (P.proj_add c).symm
    have he := sub_eq_zero.mp (hhom (r := Parity.even) (c' := P.proj Parity.even c) m n k
      (by simp [P.proj_comp]))
    have ho := sub_eq_zero.mp (hhom (r := Parity.odd) (c' := P.proj Parity.odd c) m n k
      (by simp [P.proj_comp]))
    have hLsupp : ∀ x : V, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        genChoose (m : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b) x = 0 := by
      intro x
      obtain ⟨N, hN⟩ := P.truncation a b
      refine ⟨Int.toNat (max ((N : ℤ) - k) 0), fun j hj => ?_⟩
      rw [hN (k + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
    have hRsupp : ∀ x : V, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          (P.prod (m + k - j) a (P.prod (n + j) b x) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • P.prod (n + k - j) b (P.prod (m + j) a x)) = 0 := by
      intro x
      obtain ⟨N₁, hN₁⟩ := P.truncation b x
      obtain ⟨N₂, hN₂⟩ := P.truncation a x
      refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) (Int.toNat (max ((N₂ : ℤ) - m) 0)), fun j hj => ?_⟩
      rw [hN₁ (n + j) (by omega), hN₂ (m + j) (by omega), map_zero, map_zero, smul_zero,
        sub_self, smul_zero]
    rw [hsplit]
    have hLadd :
        finiteSum (fun j => genChoose (m : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b)
          (P.proj Parity.even c + P.proj Parity.odd c)) =
        finiteSum (fun j => genChoose (m : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b)
          (P.proj Parity.even c)) +
        finiteSum (fun j => genChoose (m : 𝕜) j • P.prod (m + n - j) (P.prod (k + j) a b)
          (P.proj Parity.odd c)) := by
      rw [← finiteSum_add (hLsupp _) (hLsupp _)]
      refine finiteSum_congr fun j => ?_
      rw [map_add, smul_add]
    have hRadd :
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          (P.prod (m + k - j) a (P.prod (n + j) b (P.proj Parity.even c + P.proj Parity.odd c)) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
              P.prod (n + k - j) b (P.prod (m + j) a (P.proj Parity.even c + P.proj Parity.odd c)))) =
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          (P.prod (m + k - j) a (P.prod (n + j) b (P.proj Parity.even c)) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
              P.prod (n + k - j) b (P.prod (m + j) a (P.proj Parity.even c)))) +
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          (P.prod (m + k - j) a (P.prod (n + j) b (P.proj Parity.odd c)) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
              P.prod (n + k - j) b (P.prod (m + j) a (P.proj Parity.odd c)))) := by
      rw [← finiteSum_add (hRsupp _) (hRsupp _)]
      refine finiteSum_congr fun j => ?_
      simp only [map_add, smul_add, smul_sub]
      abel
    rw [hLadd, hRadd, he, ho]
  -- Let `c'` be even or odd. `B u v w` is the difference of the two sides for `c'` and `m = u`, `n = v`, `k = w`.
  intro r c' m' n' k' hc'
  let L : ℤ → ℤ → ℤ → V := fun u v w =>
    finiteSum (fun j => genChoose (u : 𝕜) j • P.prod (u + v - j) (P.prod (w + j) a b) c')
  let R1 : ℤ → ℤ → ℤ → V := fun u v w =>
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) •
      P.prod (u + w - j) a (P.prod (v + j) b c'))
  let R2 : ℤ → ℤ → ℤ → V := fun u v w =>
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) •
      ((intSign 𝕜 w * Parity.koszulSign 𝕜 p q) • P.prod (v + w - j) b (P.prod (u + j) a c')))
  let B : ℤ → ℤ → ℤ → V := fun u v w => L u v w - (R1 u v w - R2 u v w)
  have hLsupp : ∀ u v w : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      genChoose (u : 𝕜) j • P.prod (u + v - j) (P.prod (w + j) a b) c' = 0 := by
    intro u v w
    obtain ⟨N, hN⟩ := P.truncation a b
    refine ⟨Int.toNat (max ((N : ℤ) - w) 0), fun j hj => ?_⟩
    rw [hN (w + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  have hR1supp : ∀ u v w : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) • P.prod (u + w - j) a (P.prod (v + j) b c') = 0 := by
    intro u v w
    obtain ⟨N, hN⟩ := P.truncation b c'
    refine ⟨Int.toNat (max ((N : ℤ) - v) 0), fun j hj => ?_⟩
    rw [hN (v + j) (by omega), map_zero, smul_zero]
  have hR2supp : ∀ u v w : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) •
        ((intSign 𝕜 w * Parity.koszulSign 𝕜 p q) • P.prod (v + w - j) b (P.prod (u + j) a c')) = 0 := by
    intro u v w
    obtain ⟨N, hN⟩ := P.truncation a c'
    refine ⟨Int.toNat (max ((N : ℤ) - u) 0), fun j hj => ?_⟩
    rw [hN (u + j) (by omega), map_zero, smul_zero, smul_zero]
  have hgoal_eq :
      finiteSum (fun j => genChoose (m' : 𝕜) j • P.prod (m' + n' - j) (P.prod (k' + j) a b) c') -
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k' : 𝕜) j) •
        (P.prod (m' + k' - j) a (P.prod (n' + j) b c') -
          (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • P.prod (n' + k' - j) b (P.prod (m' + j) a c'))) =
      B m' n' k' := by
    dsimp only [B, L, R1, R2]
    congr 1
    rw [← finiteSum_sub (hR1supp m' n' k') (hR2supp m' n' k')]
    refine finiteSum_congr fun j => ?_
    rw [smul_sub]
  rw [hgoal_eq]
  -- The recursion `B u v (w + 1) = B (u + 1) v w - B u (v + 1) w` follows from Pascal's rule. It holds for `L`, for
  -- `R1` and for `R2` separately.
  have hL_rec : ∀ u v w : ℤ, L u v (w + 1) = L (u + 1) v w - L u (v + 1) w := by
    intro u v w
    dsimp only [L]
    rw [← finiteSum_sub (hLsupp (u + 1) v w) (hLsupp u (v + 1) w)]
    have hdiff : ∀ j : ℕ,
        genChoose ((u + 1 : ℤ) : 𝕜) j • P.prod (u + 1 + v - j) (P.prod (w + j) a b) c' -
          genChoose (u : 𝕜) j • P.prod (u + (v + 1) - j) (P.prod (w + j) a b) c' =
        (if j = 0 then 0 else genChoose (u : 𝕜) (j - 1) •
          P.prod (u + v - (j - 1 : ℕ)) (P.prod (w + 1 + (j - 1 : ℕ)) a b) c') := by
      intro j
      cases j with
      | zero =>
        simp only [↓reduceIte, genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero, add_zero]
        rw [show u + 1 + v = u + (v + 1) by omega, sub_self]
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Int.cast_add, Int.cast_one, ← genChoose_succ_succ, add_smul,
          show u + 1 + v - ((j' + 1 : ℕ) : ℤ) = u + v - (j' : ℤ) by omega,
          show u + (v + 1) - ((j' + 1 : ℕ) : ℤ) = u + v - (j' : ℤ) by omega,
          show w + ((j' + 1 : ℕ) : ℤ) = w + 1 + (j' : ℤ) by omega]
        abel
    rw [finiteSum_congr hdiff]
    symm
    rw [finiteSum_shift (by simp)]
    · refine finiteSum_congr fun j => by simp
    · obtain ⟨N, hN⟩ := P.truncation a b
      refine ⟨Int.toNat (max ((N : ℤ) - w) 0) + 1, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hN (w + 1 + j') (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  have hR1_rec : ∀ u v w : ℤ, R1 u v (w + 1) = R1 (u + 1) v w - R1 u (v + 1) w := by
    intro u v w
    dsimp only [R1]
    have hshift :
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) •
          P.prod (u + w - j) a (P.prod (v + 1 + j) b c')) =
        finiteSum (fun j => if j = 0 then 0 else
          ((-1 : 𝕜) ^ (j - 1) * genChoose (w : 𝕜) (j - 1)) •
            P.prod (u + (w + 1) - j) a (P.prod (v + j) b c')) := by
      symm
      rw [finiteSum_shift (by simp)]
      · refine finiteSum_congr fun j => ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show u + (w + 1) - ((j + 1 : ℕ) : ℤ) = u + w - (j : ℤ) by omega,
          show v + ((j + 1 : ℕ) : ℤ) = v + 1 + (j : ℤ) by omega]
      · obtain ⟨N, hN⟩ := P.truncation b c'
        refine ⟨Int.toNat (max ((N : ℤ) - v) 0) + 1, fun j hj => ?_⟩
        cases j with
        | zero => simp
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hN (v + (j' + 1 : ℕ)) (by omega), map_zero, smul_zero]
    rw [hshift, ← finiteSum_sub (hR1supp (u + 1) v w)]
    · refine finiteSum_congr fun j => ?_
      cases j with
      | zero =>
        simp only [↓reduceIte, sub_zero, pow_zero, genChoose_zero_right, mul_one, one_smul,
          Nat.cast_zero, add_zero]
        rw [show u + (w + 1) = u + 1 + w by omega]
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show u + 1 + w - ((j' + 1 : ℕ) : ℤ) = u + (w + 1) - ((j' + 1 : ℕ) : ℤ) by omega,
          ← sub_smul, Int.cast_add, Int.cast_one, ← genChoose_succ_succ]
        congr 1
        rw [pow_succ]; ring
    · obtain ⟨N, hN⟩ := P.truncation b c'
      refine ⟨Int.toNat (max ((N : ℤ) - v) 0) + 1, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hN (v + (j' + 1 : ℕ)) (by omega), map_zero, smul_zero]
  have hR2_rec : ∀ u v w : ℤ, R2 u v (w + 1) = R2 (u + 1) v w - R2 u (v + 1) w := by
    intro u v w
    dsimp only [R2]
    have hshift :
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (w : 𝕜) j) •
          ((intSign 𝕜 w * Parity.koszulSign 𝕜 p q) • P.prod (v + w - j) b (P.prod (u + 1 + j) a c'))) =
        finiteSum (fun j => if j = 0 then 0 else
          ((-1 : 𝕜) ^ (j - 1) * genChoose (w : 𝕜) (j - 1)) •
            ((intSign 𝕜 w * Parity.koszulSign 𝕜 p q) •
              P.prod (v + (w + 1) - j) b (P.prod (u + j) a c'))) := by
      symm
      rw [finiteSum_shift (by simp)]
      · refine finiteSum_congr fun j => ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show v + (w + 1) - ((j + 1 : ℕ) : ℤ) = v + w - (j : ℤ) by omega,
          show u + ((j + 1 : ℕ) : ℤ) = u + 1 + (j : ℤ) by omega]
      · obtain ⟨N, hN⟩ := P.truncation a c'
        refine ⟨Int.toNat (max ((N : ℤ) - u) 0) + 1, fun j hj => ?_⟩
        cases j with
        | zero => simp
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hN (u + (j' + 1 : ℕ)) (by omega), map_zero, smul_zero, smul_zero]
    rw [hshift, ← finiteSum_sub]
    · refine finiteSum_congr fun j => ?_
      cases j with
      | zero =>
        simp only [↓reduceIte, zero_sub, pow_zero, genChoose_zero_right, mul_one, one_smul,
          Nat.cast_zero, sub_zero, add_zero, intSign_add, intSign_one, mul_neg_one, neg_mul,
          neg_smul]
        rw [show v + (w + 1) = v + 1 + w by omega]
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show v + 1 + w - ((j' + 1 : ℕ) : ℤ) = v + (w + 1) - ((j' + 1 : ℕ) : ℤ) by omega,
          smul_smul, smul_smul, smul_smul, ← sub_smul, Int.cast_add, Int.cast_one,
          ← genChoose_succ_succ, intSign_add, intSign_one]
        congr 1
        rw [pow_succ]; ring
    · obtain ⟨N, hN⟩ := P.truncation a c'
      refine ⟨Int.toNat (max ((N : ℤ) - u) 0) + 1, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hN (u + (j' + 1 : ℕ)) (by omega), map_zero, smul_zero, smul_zero]
    · exact hR2supp u (v + 1) w
  have hB_rec : ∀ u v w : ℤ, B u v (w + 1) = B (u + 1) v w - B u (v + 1) w := by
    intro u v w
    dsimp only [B]
    rw [hL_rec u v w, hR1_rec u v w, hR2_rec u v w]
    abel
  -- `B u v w = 0` for all `w ≥ K₀`, by the locality of `a` and `b` and because `a₍ₙ₎b = 0` for large `n`.
  obtain ⟨Nloc_ab, hloc_ab⟩ := P.locality ha hb
  obtain ⟨Ntr_ab, htr_ab⟩ := P.truncation a b
  let K₀ : ℕ := max Nloc_ab Ntr_ab
  have hB_large_k : ∀ (u v : ℤ) (w : ℤ), (K₀ : ℤ) ≤ w → B u v w = 0 := by
    intro u v w hw
    lift w to ℕ using (by omega)
    have hL0 : L u v (w : ℤ) = 0 := by
      apply finiteSum_eq_zero
      intro j
      rw [htr_ab ((w : ℤ) + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
    have hloc_w := P.locality_mono (by omega : Nloc_ab ≤ w) hloc_ab u v c'
    have hR1_eq : R1 u v (w : ℤ) =
        ∑ j ∈ Finset.range (w + 1), ((-1 : 𝕜) ^ j * (Nat.choose w j : 𝕜)) •
          P.prod (u + w - j) a (P.prod (v + j) b c') := by
      dsimp only [R1]
      rw [finiteSum_eq_sum_range (N := w + 1)]
      · refine Finset.sum_congr rfl fun j _ => by rw [Int.cast_natCast, genChoose_natCast]
      · intro j hj
        rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, mul_zero, zero_smul]
    have hR2_eq : R2 u v (w : ℤ) =
        ∑ j ∈ Finset.range (w + 1), ((-1 : 𝕜) ^ j * (Nat.choose w j : 𝕜)) •
          (Parity.koszulSign 𝕜 p q • P.prod (v + j) b (P.prod (u + w - j) a c')) := by
      dsimp only [R2]
      rw [finiteSum_eq_sum_range (N := w + 1)]
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hidx : w + 1 - 1 - j = w - j := by omega
        rw [hidx, Int.cast_natCast, genChoose_natCast, Nat.choose_symm hjw, smul_smul, smul_smul,
          intSign_natCast]
        have hpow : (-1 : 𝕜) ^ (w - j) * (-1 : 𝕜) ^ w = (-1 : 𝕜) ^ j := by
          rw [← pow_add, show w - j + w = 2 * (w - j) + j by omega, pow_add, pow_mul]
          norm_num
        have hsc : (-1 : 𝕜) ^ (w - j) * (Nat.choose w j : 𝕜) *
            ((-1 : 𝕜) ^ w * Parity.koszulSign 𝕜 p q) =
            (-1 : 𝕜) ^ j * (Nat.choose w j : 𝕜) * Parity.koszulSign 𝕜 p q := by
          calc (-1 : 𝕜) ^ (w - j) * (Nat.choose w j : 𝕜) * ((-1 : 𝕜) ^ w * Parity.koszulSign 𝕜 p q)
              = ((-1 : 𝕜) ^ (w - j) * (-1 : 𝕜) ^ w) * ((Nat.choose w j : 𝕜) * Parity.koszulSign 𝕜 p q) := by ring
            _ = (-1 : 𝕜) ^ j * ((Nat.choose w j : 𝕜) * Parity.koszulSign 𝕜 p q) := by rw [hpow]
            _ = _ := by ring
        rw [hsc, show v + (w : ℤ) - ((w - j : ℕ) : ℤ) = v + (j : ℤ) by omega,
          show u + ((w - j : ℕ) : ℤ) = u + (w : ℤ) - (j : ℤ) by omega]
      · intro j hj
        rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, mul_zero, zero_smul]
    dsimp only [B]
    rw [hL0, hR1_eq, hR2_eq, ← Finset.sum_sub_distrib]
    have hsub : ∑ j ∈ Finset.range (w + 1),
        (((-1 : 𝕜) ^ j * (Nat.choose w j : 𝕜)) • P.prod (u + w - j) a (P.prod (v + j) b c') -
          ((-1 : 𝕜) ^ j * (Nat.choose w j : 𝕜)) •
            (Parity.koszulSign 𝕜 p q • P.prod (v + j) b (P.prod (u + w - j) a c'))) = 0 := by
      rw [← hloc_w]
      refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
    rw [hsub, sub_zero]
  -- `B u v w = 0` for all `u ≥ M₀`, by weak associativity and because `a₍ₙ₎c' = 0` for large `n`.
  obtain ⟨Nloc_ac, hloc_ac⟩ := P.locality ha hc'
  obtain ⟨Ntr_ac, htr_ac⟩ := P.truncation a c'
  let M₀ : ℕ := max Nloc_ac Ntr_ac
  have hB_large_m : ∀ (u v w : ℤ), (M₀ : ℤ) ≤ u → B u v w = 0 := by
    intro u v w hu
    lift u to ℕ using (by omega)
    have hR20 : R2 (u : ℤ) v w = 0 := by
      apply finiteSum_eq_zero
      intro j
      rw [htr_ac ((u : ℤ) + j) (by omega), map_zero, smul_zero, smul_zero]
    have hwa := P.weak_assoc_homog ha hb hc'
      (P.locality_mono (by omega : Nloc_ac ≤ u) hloc_ac) v w
    dsimp only [B]
    rw [hR20, sub_zero]
    exact sub_eq_zero.mpr hwa
  -- By descending induction on the last argument, `B u v (K₀ - d) = 0` for all `d ≥ 0`.
  have hdown : ∀ d : ℕ, ∀ u v : ℤ, B u v ((K₀ : ℤ) - d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro u v
      simpa using hB_large_k u v (K₀ : ℤ) (le_refl _)
    | succ d ih =>
      have hshift : ∀ (t : ℕ) (u v : ℤ),
          B u v ((K₀ : ℤ) - (d + 1 : ℕ)) = B (u + t) (v - t) ((K₀ : ℤ) - (d + 1 : ℕ)) := by
        intro t
        induction t with
        | zero => intro u v; simp
        | succ t iht =>
          intro u v
          have hstep := hB_rec (u + t) (v - (t + 1 : ℕ)) ((K₀ : ℤ) - (d + 1 : ℕ))
          have hidx1 : (K₀ : ℤ) - ((d + 1 : ℕ) : ℤ) + 1 = (K₀ : ℤ) - (d : ℤ) := by omega
          have hidx2 : v - ((t + 1 : ℕ) : ℤ) + 1 = v - (t : ℤ) := by omega
          have hidx3 : u + (t : ℤ) + 1 = u + ((t + 1 : ℕ) : ℤ) := by omega
          rw [hidx1, ih, hidx2, hidx3] at hstep
          have heq := (sub_eq_zero.mp hstep.symm).symm
          exact (iht u v).trans heq
      intro u v
      let t : ℕ := Int.toNat (max ((M₀ : ℤ) - u) 0)
      rw [hshift t u v]
      exact hB_large_m (u + t) (v - t) _ (by omega)
  by_cases hk : (K₀ : ℤ) ≤ k'
  · exact hB_large_k m' n' k' hk
  · let d : ℕ := Int.toNat ((K₀ : ℤ) - k')
    have hd : k' = (K₀ : ℤ) - d := by omega
    rw [hd]
    exact hdown d m' n'

end PreVertexSuperAlgebra

/-- The data `P` with locality (`PreVertexSuperAlgebra`) define a vertex superalgebra. Its products, vacuum, translation
operator and parity are those of `P`, and the Borcherds identity is `PreVertexSuperAlgebra.borcherds_of_locality`. -/
@[instance_reducible]
def ofLocality (P : PreVertexSuperAlgebra 𝕜 V) : VertexSuperAlgebra 𝕜 V where
  proj := P.proj
  proj_add := P.proj_add
  proj_comp := P.proj_comp
  vac := P.vac
  proj_vac := P.proj_vac
  T := P.T
  proj_T := P.proj_T
  T_vac := P.T_vac
  prod := P.prod
  proj_prod := P.proj_prod
  truncation := P.truncation
  vac_neg_one := P.vac_neg_one
  vac_prod_ne := P.vac_prod_ne
  prod_vac_neg_one := P.prod_vac_neg_one
  prod_vac_nonneg := P.prod_vac_nonneg
  prod_T_left := P.prod_T_left
  T_prod := P.T_prod
  borcherds := fun c m n k ha hb => P.borcherds_of_locality c m n k ha hb

end OfLocality

end VertexAlgebraTools.VertexSuperAlgebra
