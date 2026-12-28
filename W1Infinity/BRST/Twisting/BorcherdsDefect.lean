module

public import W1Infinity.BRST.Twisting.Loc
public import W1Infinity.BRST.Cohomology.SuperModule
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# The modes on the localization of a module, and the Borcherds identity

Let `S` be a module over a vertex superalgebra `V` on the space `M`, let `u ∈ V` be even, `P ∈ ℤ`, and let
`e = u₍P₎` be the operator on `M`. Suppose that `u` is ad-nilpotent on `V` (`IsAdNilpotent`): for every `a ∈ V` the
products `u₍ⱼ₁₎(u₍ⱼ₂₎(⋯ u₍ⱼ_N₎ a))`, `jᵢ ≥ 0`, vanish for large `N`. This file extends the modes of `S` to the
localization `M[e⁻¹]` (`Loc`) and proves the Borcherds identity there. The module structure itself is in `ModuleLoc`.

* `adOp_act_apply`: `[e, a₍ₙ₎] = ∑ⱼ C(P, j) (u₍ⱼ₎a)₍P+n-j₎`, the commutator formula.
* `act_mem_adNil`: **all modes `a₍ₙ₎` lie in `adNil e`**, so they act on `M[e⁻¹]` (`locActs`).
* `exists_loc_act_eq_zero`: the truncation property of the extended modes.
* `bDef`: the defect of the Borcherds identity, the difference of its two sides.
* `bDef_eq_zero`: **the descent.** The defect vanishes everywhere, if it vanishes on a subspace `X₀`, if every vector
  is mapped into `X₀` by a power of an injective operator `e`, and if the commutator with `e` maps the defect for
  `(a, b)` to a combination of the defects for `(u₍ᵢ₎a, b)` and `(a, u₍ᵢ₎b)` (`IsDefectStable`).
* `isDefectStable_of_comm`: **the defect is stable** for any family of operators `O` with the truncation property
  and an operator `E` with the commutator formula `[E, O x c] = ∑ᵢ C(P,i) O(P+x-i)(u₍ᵢ₎c)`.
* `Loc.isDefectStable_locActs`: **the defect of the extended modes is stable**: the case `E = e` on the
  localization, where the commutator formula holds because the extension of the operators is multiplicative.
* `Loc.locActs_borcherds`: **the Borcherds identity for the extended modes.**
* `sum_range_sum_range_eq_sum_diag`, `sum_range_vandermonde`: a double sum over a box as a sum along the
  antidiagonals, and the Chu–Vandermonde identity in this form.

*Proof of the truncation.* If `e^K w = m/1`, then `e^{K+N} a₍ₙ₎ w = x'_n (m/1)` with
`x'_n = ∑_{i<N} C(K+N,i) ((ad e)^i a₍ₙ₎) e^{N-i}`, and `(ad e)^i a₍ₙ₎` is a combination of modes `b₍ₙ'₎` with
`n' ≥ n + iP - (const)`, which annihilate a given vector for large `n`.

*Proof of the descent.* Induction on the power of `e` and, inside, on the sum of the nilpotency orders of `a` and `b`.
If `e^{K+1} w ∈ X₀`, then `e w` is covered by the outer induction, and `e (Def w) = Def (e w) + (defects of u₍ᵢ₎a and
u₍ᵢ₎b at w) = 0`; since `e` is injective, `Def w = 0`. For the localization `X₀` is the image of `M`, where the defect
is the image of the defect of `S`, and `e` is bijective on `M[e⁻¹]`.

*Proof of the stability.* All sums over `j` and `i` are taken in one common range `j, i < B`, beyond the truncation
orders of all vectors that occur; the terms outside vanish. On the right side, `[E, a₍ₓ₎b₍ᵧ₎] = [E, a₍ₓ₎]b₍ᵧ₎ +
a₍ₓ₎[E, b₍ᵧ₎]`, and the four pieces of the term `j` are the terms `j` of the right sides for `(u₍ᵢ₎a, b)` and
`(a, u₍ᵢ₎b)` (`bRhs_stable`). On the left side, `[E, (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎] = ∑ᵢ C(P,i) (u₍ᵢ₎(a₍ₖ₊ⱼ₎b))₍P+m+n-j-i₎`, and
`u₍ᵢ₎(a₍ₖ₊ⱼ₎b) = a₍ₖ₊ⱼ₎(u₍ᵢ₎b) + ∑ₗ C(i,l) (u₍ₗ₎a)₍ᵢ₊ₖ₊ⱼ₋ₗ₎b` by the commutator formula in `V` (`u` is even). The
first part gives the left sides for `(a, u₍ᵢ₎b)`; in the second, `C(P,i) C(i,l) = C(P,l) C(P-l,i-l)` and
`∑_{j+i'=t} C(m,j) C(P-l,i') = C(m+P-l,t)` give the left sides for `(u₍ₗ₎a, b)` (`bLhs_stable`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open W1Infinity.BRST.Cohomology (VertexSuperModule)

/-! ### Sums over a box -/

section Sums

variable {G : Type*} [AddCommMonoid G]

/-- **A double sum over a box is a sum along the antidiagonals**, if the terms with `i + j ≥ T` vanish and the box
contains the triangle `i + j < T`. -/
theorem sum_range_sum_range_eq_sum_diag {T A B : ℕ} (F : ℕ → ℕ → G) (hF : ∀ i j, T ≤ i + j → F i j = 0)
    (hA : T ≤ A) (hB : T ≤ B) :
    ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, F i j =
      ∑ s ∈ Finset.range T, ∑ i ∈ Finset.range (s + 1), F i (s - i) := by
  rw [Finset.sum_range_diag_flip]
  -- only the triangle `i + j < T` contributes
  have h1 : ∀ i ∈ Finset.range T, ∑ j ∈ Finset.range (T - i), F i j = ∑ j ∈ Finset.range B, F i j :=
    fun i _ => Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => hF i j (by
      simp only [Finset.mem_range, not_lt] at hj; omega)
  rw [Finset.sum_congr rfl h1]
  exact (Finset.sum_subset (Finset.range_mono hA) fun i _ hi => Finset.sum_eq_zero fun j _ => hF i j (by
    simp only [Finset.mem_range, not_lt] at hi; omega)).symm

end Sums

section Vandermonde

variable {R X : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup X] [Module R X]

/-- **The Chu–Vandermonde identity in a box**: `∑_{i<A, j<B} C(x,i) C(y,j) g(i+j) = ∑_{t<T} C(x+y,t) g(t)` if
`g(t) = 0` for `t ≥ T` and `T ≤ A`, `T ≤ B`. -/
theorem sum_range_vandermonde (x y : R) (g : ℕ → X) {T A B : ℕ} (hg : ∀ t, T ≤ t → g t = 0) (hA : T ≤ A)
    (hB : T ≤ B) :
    ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, (genChoose x i * genChoose y j) • g (i + j) =
      ∑ t ∈ Finset.range T, genChoose (x + y) t • g t := by
  rw [sum_range_sum_range_eq_sum_diag _ (fun i j h => by rw [hg _ h, smul_zero]) hA hB]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← genChoose_add, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- **Vandermonde with an absorbed factor**: the sum `∑_{i,j<B} C(m,j) C(P,i) C(i,l) g(i-l+j)` is
`C(P,l) ∑_{t<T} C(m+P-l,t) g(t)`, if `g(t) = 0` for `t ≥ T` and `T + l ≤ B`. -/
theorem sum_range_vandermonde_absorb (m P : R) (l : ℕ) (g : ℕ → X) {T B : ℕ} (hg : ∀ t, T ≤ t → g t = 0)
    (hB : T + l ≤ B) :
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B,
        (genChoose m j * genChoose P i * genChoose (i : R) l) • g (i - l + j) =
      genChoose P l • ∑ t ∈ Finset.range T, genChoose (m + P - l) t • g t := by
  -- the terms with `i < l` vanish, and `i = l + i'` for the others
  rw [show B = l + (B - l) by omega, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range l) fun i hi => by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [genChoose_natCast, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero, zero_smul],
    zero_add]
  have h1 : ∀ i' j : ℕ, (genChoose m j * genChoose P (l + i') * genChoose ((l + i' : ℕ) : R) l) • g (l + i' - l + j) =
      genChoose P l • ((genChoose (P - l) i' * genChoose m j) • g (i' + j)) := fun i' j => by
    rw [genChoose_natCast, mul_assoc, genChoose_mul_choose, Nat.add_sub_cancel_left, smul_smul]
    congr 1
    ring
  simp only [h1, ← Finset.smul_sum]
  congr 1
  rw [sum_range_vandermonde _ _ g hg (by omega) (by omega)]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  ring

end Vandermonde

section Modes

variable {R V M : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M]

variable (R) in
/-- The iterated products `u₍ⱼ₁₎(u₍ⱼ₂₎(⋯ u₍ⱼ_N₎ a))` for the list `[j₁, …, j_N]`. -/
def iterProd (u : V) (l : List ℕ) (a : V) : V := l.foldr (fun (j : ℕ) (b : V) => prod (𝕜 := R) (j : ℤ) u b) a

variable (R) in
/-- **`u` is ad-nilpotent on `V`**: for every `a` all products of `N` nonnegative modes of `u` with `a` vanish, for
some `N`. -/
def IsAdNilpotent (u : V) : Prop := ∀ a : V, ∃ N : ℕ, ∀ l : List ℕ, l.length = N → iterProd R u l a = 0

variable (S : VertexSuperModule R V M) {u : V} (hu : proj (𝕜 := R) Parity.even u = u) (P : ℤ)

/-- The terms of a commutator formula vanish for large `j`. -/
theorem exists_comm_terms_eq_zero (a : V) (n : ℤ) (v : M) : ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    genChoose (P : R) j • S.act (P + n - j) (prod (𝕜 := R) j u a) v = 0 := by
  obtain ⟨J, hJ⟩ := VertexSuperAlgebra.truncation (𝕜 := R) u a
  exact ⟨J, fun j hj => by rw [hJ j (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩

include hu in
/-- **The commutator with the mode `u₍P₎`** of an even vector: `[u₍P₎, a₍ₙ₎] = ∑ⱼ C(P,j) (u₍ⱼ₎a)₍P+n-j₎`. -/
theorem adOp_act_apply (a : V) (n : ℤ) (v : M) : adOp (S.act P u) (S.act n a) v =
    finiteSum (fun j => genChoose (P : R) j • S.act (P + n - j) (prod (𝕜 := R) j u a) v) := by
  rw [adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  -- the formula for the even and the odd part of `a`
  have h : ∀ q : Parity, S.act P u (S.act n (proj (𝕜 := R) q a) v) - S.act n (proj (𝕜 := R) q a) (S.act P u v) =
      finiteSum (fun j => genChoose (P : R) j • S.act (P + n - j) (prod (𝕜 := R) j u (proj (𝕜 := R) q a)) v) :=
    fun q => by
      rw [S.comm_formula hu (proj_self (𝕜 := R) q a), Parity.koszulSign_even_left, one_smul, add_sub_cancel_left]
  have ha := proj_add (𝕜 := R) a
  conv_lhs => rw [← ha, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, add_sub_add_comm, h, h]
  rw [← finiteSum_add (exists_comm_terms_eq_zero S P _ n v) (exists_comm_terms_eq_zero S P _ n v)]
  refine finiteSum_congr fun j => ?_
  rw [← smul_add, ← LinearMap.add_apply, ← map_add, ← map_add, ha]

include hu in
/-- **The powers of `ad u₍P₎` vanish on the modes of `a`** if all products of `N` nonnegative modes of `u` with `a`
vanish. -/
theorem adOp_pow_act_eq_zero (N : ℕ) : ∀ a : V, (∀ l : List ℕ, l.length = N → iterProd R u l a = 0) →
    ∀ n : ℤ, (adOp (S.act P u) ^ N) (S.act n a) = 0 := by
  induction N with
  | zero =>
    intro a ha n
    have h0 : a = 0 := ha [] rfl
    rw [h0, map_zero, map_zero]
  | succ N ih =>
    intro a ha n
    -- the products of `N` modes with `u₍ⱼ₎a` are products of `N + 1` modes with `a`
    have hj : ∀ j : ℕ, ∀ l : List ℕ, l.length = N → iterProd R u l (prod (𝕜 := R) (j : ℤ) u a) = 0 :=
      fun j l hl => by
        have := ha (l ++ [j]) (by rw [List.length_append, hl]; rfl)
        rwa [iterProd, List.foldr_append] at this
    refine LinearMap.ext fun v => ?_
    rw [pow_succ, mul_apply_eq_comp]
    obtain ⟨J, hJ⟩ := VertexSuperAlgebra.truncation (𝕜 := R) u a
    have hsum : adOp (S.act P u) (S.act n a) =
        ∑ j ∈ Finset.range J, genChoose (P : R) j • S.act (P + n - j) (prod (𝕜 := R) j u a) := by
      refine LinearMap.ext fun w => ?_
      rw [adOp_act_apply S hu P a n w, finiteSum_eq_sum_range (N := J) fun j hj => by
        rw [hJ j (by omega), map_zero, LinearMap.zero_apply, smul_zero], LinearMap.sum_apply]
      rfl
    rw [hsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ih _ (hj j) _, smul_zero, LinearMap.zero_apply]

variable {S P}

include hu in
/-- The powers of `ad u₍P₎` applied to `a₍ₙ₎` annihilate a given vector for large `n`. -/
theorem eventually_adOp_pow_act_apply_eq_zero (i : ℕ) : ∀ (a : V) (m : M),
    ∀ᶠ n in Filter.atTop, ((adOp (S.act P u) ^ i) (S.act n a)) m = 0 := by
  induction i with
  | zero =>
    intro a m
    obtain ⟨N, hN⟩ := S.truncation a m
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by rw [pow_zero, one_apply_eq_self]; exact hN n hn⟩
  | succ i ih =>
    intro a m
    obtain ⟨J, hJ⟩ := VertexSuperAlgebra.truncation (𝕜 := R) u a
    -- the commutator is a finite sum of modes of the vectors `u₍ⱼ₎a`, `j < J`
    have h : ∀ᶠ n in Filter.atTop, ∀ j ∈ Finset.range J,
        ((adOp (S.act P u) ^ i) (S.act (n + (P - j)) (prod (𝕜 := R) j u a))) m = 0 :=
      (Filter.eventually_all_finset (Finset.range J)).mpr fun j _ => by
        obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (ih (prod (𝕜 := R) j u a) m)
        exact Filter.eventually_atTop.mpr ⟨n₀ - (P - j), fun n hn => hn₀ (n + (P - j)) (by omega)⟩
    filter_upwards [h] with n hn
    have hsum : adOp (S.act P u) (S.act n a) =
        ∑ j ∈ Finset.range J, genChoose (P : R) j • S.act (P + n - j) (prod (𝕜 := R) j u a) := by
      refine LinearMap.ext fun w => ?_
      rw [adOp_act_apply S hu P a n w, finiteSum_eq_sum_range (N := J) fun j hj => by
        rw [hJ j (by omega), map_zero, LinearMap.zero_apply, smul_zero], LinearMap.sum_apply]
      rfl
    rw [pow_succ, mul_apply_eq_comp, hsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_smul, LinearMap.smul_apply, show P + n - (j : ℤ) = n + (P - j) by ring, hn j hj, smul_zero]

variable (S P) (hnil : IsAdNilpotent R u)

include hu hnil in
/-- **The modes of all vectors lie in `adNil u₍P₎`.** -/
theorem act_mem_adNil (n : ℤ) (a : V) : S.act n a ∈ adNil (S.act P u) := by
  obtain ⟨N, hN⟩ := hnil a
  exact ⟨N, adOp_pow_act_eq_zero S hu P N a hN n⟩

/-- The modes of the vectors as elements of `adNil u₍P₎`. -/
def actAdNil (n : ℤ) : V →ₗ[R] adNil (S.act P u) where
  toFun a := ⟨S.act n a, act_mem_adNil S hu P hnil n a⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c a := Subtype.ext (map_smul _ c a)

/-- The element `actAdNil n a` of `adNil u₍P₎` is the mode `a₍ₙ₎`. -/
@[simp] theorem coe_actAdNil (n : ℤ) (a : V) :
    ((actAdNil S hu P hnil n a : adNil (S.act P u)) : Module.End R M) = S.act n a := rfl

omit [Algebra ℚ R] in
/-- `(locAct e x)^k = locAct e (x^k)`. -/
theorem locAct_pow {e : Module.End R M} (x : adNil e) (k : ℕ) : locAct e (x ^ k) = locAct e x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, locAct_one]
  | succ k ih => rw [pow_succ, pow_succ, locAct_mul, ih]

omit [Algebra ℚ R] in
/-- The powers of `e` act injectively on `M[e⁻¹]`. -/
theorem locAct_pow_injective (e : Module.End R M) (k : ℕ) : Function.Injective (locAct e (adNilSelf e ^ k)) := by
  rw [locAct_pow, FunLike.coe_pow_eq_iterate]
  exact (locAct_self_bijective e).1.iterate k

include hu in
/-- **The truncation property of the localized modes.** -/
theorem exists_loc_act_eq_zero (a : V) (w : Loc (S.act P u)) : ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n →
    locAct _ (actAdNil S hu P hnil n a) w = 0 := by
  obtain ⟨k, m, hkm⟩ := exists_pow_locAct_eq (S.act P u) w
  obtain ⟨N, hN⟩ := hnil a
  -- `e^{k+N} a₍ₙ₎ = x'ₙ e^k`, and `x'ₙ m = 0` for large `n`
  have h := (Filter.eventually_all_finset (Finset.range N)).mpr fun i _ =>
    eventually_adOp_pow_act_apply_eq_zero (S := S) (P := P) hu i a (((S.act P u) ^ (N - i)) m)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨n₀.toNat, fun n hn => locAct_pow_injective (S.act P u) (k + N) ?_⟩
  have hx := pow_add_mul_eq_oreNumOf (S.act P u) (x := actAdNil S hu P hnil n a)
    (adOp_pow_act_eq_zero S hu P N a hN n) k
  rw [← mul_apply_eq_comp, ← locAct_mul, hx, locAct_mul, mul_apply_eq_comp, hkm, locAct_locOf, map_zero,
    coe_oreNumOf, LinearMap.sum_apply]
  rw [show (0 : Loc (S.act P u)) = locOf (S.act P u) 0 from (map_zero _).symm]
  congr 1
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  change _ • ((adOp (S.act P u) ^ i) (S.act n a)) _ = 0
  rw [hn₀ n (by omega) i hi, smul_zero]

/-- The operators `a ↦ a₍ₙ₎` on the localization `M[u₍P₎⁻¹]`. -/
def locActs (n : ℤ) : V →ₗ[R] Module.End R (Loc (S.act P u)) := locAct _ ∘ₗ actAdNil S hu P hnil n

/-- The operators `a₍ₙ₎` on the localization extend those on `M`: `a₍ₙ₎(m/1) = (a₍ₙ₎m)/1`. -/
theorem locActs_locOf (n : ℤ) (a : V) (m : M) :
    locActs S hu P hnil n a (locOf _ m) = locOf _ (S.act n a m) :=
  locAct_locOf _ _ m

end Modes

/-! ### The defect of the Borcherds identity -/

section Defect

variable {R V X : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup X] [Module R X]

/-- **The defect of the Borcherds identity** at the vector `w`: left side minus right side. -/
def bDef (O : ℤ → V →ₗ[R] Module.End R X) (p q : Parity) (a b : V) (m n k : ℤ) (w : X) : X :=
  finiteSum (fun j => genChoose (m : R) j • O (m + n - j) (prod (𝕜 := R) (k + j) a b) w) -
    finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
      (O (m + k - j) a (O (n + j) b w) - (intSign R k * Parity.koszulSign R p q) • O (n + k - j) b (O (m + j) a w)))

/-- The defect vanishes for `a = 0`. -/
theorem bDef_zero_left (O : ℤ → V →ₗ[R] Module.End R X) (p q : Parity) (b : V) (m n k : ℤ) (w : X) :
    bDef O p q 0 b m n k w = 0 := by
  simp [bDef, finiteSum_zero]

/-- The defect vanishes for `b = 0`. -/
theorem bDef_zero_right (O : ℤ → V →ₗ[R] Module.End R X) (p q : Parity) (a : V) (m n k : ℤ) (w : X) :
    bDef O p q a 0 m n k w = 0 := by
  simp [bDef, finiteSum_zero]

variable (R) in
/-- All products of `N` nonnegative modes of `u` with `a` vanish. -/
def NilBy (u : V) (N : ℕ) (a : V) : Prop := ∀ l : List ℕ, l.length = N → iterProd R u l a = 0

/-- If all products of `N + 1` nonnegative modes of `u` with `a` vanish, then all products of `N` modes with
`u₍ᵢ₎a` vanish. -/
theorem NilBy.prod {u a : V} {N : ℕ} (h : NilBy R u (N + 1) a) (i : ℕ) : NilBy R u N (prod (𝕜 := R) (i : ℤ) u a) :=
  fun l hl => by
    have := h (l ++ [i]) (by rw [List.length_append, hl]; rfl)
    rwa [iterProd, List.foldr_append] at this

/-- If the empty product of modes of `u` with `a` vanishes, then `a = 0`. -/
theorem NilBy.eq_zero {u a : V} (h : NilBy R u 0 a) : a = 0 := h [] rfl

/-- **The stability of the defect under the commutator with `e`**: for every pair there is a finite range of `i` such
that `e (Def w) - Def (e w)` is the combination of the defects of `(u₍ᵢ₎a, b)` and `(a, u₍ᵢ₎b)` with the shifted indices
and the coefficients `C(P, i)`. -/
def IsDefectStable (O : ℤ → V →ₗ[R] Module.End R X) (e : Module.End R X) (u : V) (P : ℤ) : Prop :=
  ∀ (p q : Parity) (a b : V), proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b → ∃ I : ℕ, ∀ (m n k : ℤ) (w : X),
    e (bDef O p q a b m n k w) - bDef O p q a b m n k (e w) =
      ∑ i ∈ Finset.range I, genChoose (P : R) i • (bDef O p q (prod (𝕜 := R) i u a) b (m + P - i) n k w +
        bDef O p q a (prod (𝕜 := R) i u b) m (n + P - i) k w)

/-- **The descent.** If the defect is stable under the commutator with an injective operator `e`, vanishes on a
subspace `X₀`, and every vector is mapped into `X₀` by a power of `e`, then it vanishes, provided `u` is even and
ad-nilpotent. -/
theorem bDef_eq_zero {O : ℤ → V →ₗ[R] Module.End R X} {e : Module.End R X} {u : V} {P : ℤ}
    (hu : proj (𝕜 := R) Parity.even u = u) (hnil : IsAdNilpotent R u) (hst : IsDefectStable O e u P)
    (he : Function.Injective e) (X₀ : Set X)
    (h₀ : ∀ (p q : Parity) (a b : V), proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b → ∀ (m n k : ℤ),
      ∀ w ∈ X₀, bDef O p q a b m n k w = 0)
    (hgen : ∀ w : X, ∃ K : ℕ, (e ^ K) w ∈ X₀)
    {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (m n k : ℤ) (w : X) :
    bDef O p q a b m n k w = 0 := by
  -- the products `u₍ᵢ₎a` have the parity of `a`
  have hpar : ∀ {r : Parity} {c : V}, proj (𝕜 := R) r c = c → ∀ i : ℤ,
      proj (𝕜 := R) r (prod (𝕜 := R) i u c) = prod (𝕜 := R) i u c := fun {r c} hc i => by
    have h := VertexSuperAlgebra.proj_prod (𝕜 := R) i Parity.even r u c
    rwa [hu, hc, Parity.even_add] at h
  -- outer induction on the power of `e`, inner induction on the nilpotency orders
  suffices H : ∀ K : ℕ, ∀ w : X, (e ^ K) w ∈ X₀ → ∀ d : ℕ, ∀ (N₁ N₂ : ℕ), N₁ + N₂ ≤ d →
      ∀ (p q : Parity) (a b : V), proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b → NilBy R u N₁ a →
        NilBy R u N₂ b → ∀ m n k : ℤ, bDef O p q a b m n k w = 0 by
    obtain ⟨K, hK⟩ := hgen w
    obtain ⟨N₁, hN₁⟩ := hnil a
    obtain ⟨N₂, hN₂⟩ := hnil b
    exact H K w hK (N₁ + N₂) N₁ N₂ le_rfl p q a b ha hb hN₁ hN₂ m n k
  intro K
  induction K with
  | zero =>
    intro w hw d N₁ N₂ _ p q a b ha hb _ _ m n k
    exact h₀ p q a b ha hb m n k w (by simpa using hw)
  | succ K ih =>
    intro w hw d
    induction d with
    | zero =>
      intro N₁ N₂ hd p q a b ha hb h₁ _ m n k
      obtain rfl : N₁ = 0 := by omega
      rw [h₁.eq_zero, bDef_zero_left]
    | succ d ihd =>
      intro N₁ N₂ hd p q a b ha hb h₁ h₂ m n k
      -- `e w` is covered by the outer induction
      have hew : bDef O p q a b m n k (e w) = 0 := by
        refine ih (e w) ?_ (N₁ + N₂) N₁ N₂ le_rfl p q a b ha hb h₁ h₂ m n k
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact hw
      -- the defects of `u₍ᵢ₎a` and `u₍ᵢ₎b` are covered by the inner induction
      have hterm : ∀ i : ℕ, bDef O p q (prod (𝕜 := R) i u a) b (m + P - i) n k w +
          bDef O p q a (prod (𝕜 := R) i u b) m (n + P - i) k w = 0 := fun i => by
        have h1 : bDef O p q (prod (𝕜 := R) i u a) b (m + P - i) n k w = 0 := by
          rcases N₁ with _ | N₁
          · rw [h₁.eq_zero, show prod (𝕜 := R) (i : ℤ) u 0 = 0 from map_zero _, bDef_zero_left]
          · exact ihd N₁ N₂ (by omega) p q _ b (hpar ha i) hb (h₁.prod i) h₂ _ n k
        have h2 : bDef O p q a (prod (𝕜 := R) i u b) m (n + P - i) k w = 0 := by
          rcases N₂ with _ | N₂
          · rw [h₂.eq_zero, show prod (𝕜 := R) (i : ℤ) u 0 = 0 from map_zero _, bDef_zero_right]
          · exact ihd N₁ N₂ (by omega) p q a _ ha (hpar hb i) h₁ (h₂.prod i) m _ k
        rw [h1, h2, add_zero]
      obtain ⟨I, hI⟩ := hst p q a b ha hb
      have h := hI m n k w
      rw [hew, sub_zero, Finset.sum_eq_zero fun i _ => by rw [hterm i, smul_zero]] at h
      exact he (h.trans (map_zero e).symm)

/-! ### The stability of the defect under a commutator formula -/

section Stability

/-- The left side `∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎ w` of the Borcherds identity for operators `O`. -/
def bLhs (O : ℤ → V →ₗ[R] Module.End R X) (a b : V) (m n k : ℤ) (w : X) : X :=
  finiteSum (fun j => genChoose (m : R) j • O (m + n - j) (prod (𝕜 := R) (k + j) a b) w)

/-- The right side of the Borcherds identity for operators `O`. -/
def bRhs (O : ℤ → V →ₗ[R] Module.End R X) (p q : Parity) (a b : V) (m n k : ℤ) (w : X) : X :=
  finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
    (O (m + k - j) a (O (n + j) b w) - (intSign R k * Parity.koszulSign R p q) • O (n + k - j) b (O (m + j) a w)))

/-- The defect is the left side minus the right side. -/
theorem bDef_eq_bLhs_sub_bRhs (O : ℤ → V →ₗ[R] Module.End R X) (p q : Parity) (a b : V) (m n k : ℤ) (w : X) :
    bDef O p q a b m n k w = bLhs O a b m n k w - bRhs O p q a b m n k w := rfl

omit [Algebra ℚ R] [VertexSuperAlgebra R V] in
/-- The operators `O (x + j) a`, `j : ℕ`, annihilate a given vector for large `j`, if `O` has the truncation
property. -/
theorem eventually_op_eq_zero {O : ℤ → V →ₗ[R] Module.End R X}
    (htr : ∀ (a : V) (w : X), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → O n a w = 0) (a : V) (w : X) (x : ℤ) :
    ∀ᶠ j : ℕ in Filter.atTop, O (x + j) a w = 0 := by
  obtain ⟨N, hN⟩ := htr a w
  exact Filter.eventually_atTop.mpr ⟨(N - x).toNat, fun j hj => hN _ (by omega)⟩

omit [AddCommGroup X] [Module R X] in
/-- The products `a₍ₖ₊ⱼ₎b`, `j : ℕ`, vanish for large `j`. -/
theorem eventually_prod_eq_zero (a b : V) (k : ℤ) :
    ∀ᶠ j : ℕ in Filter.atTop, prod (𝕜 := R) (k + j) a b = 0 := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b k
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

variable {O : ℤ → V →ₗ[R] Module.End R X} {E : Module.End R X} {u : V} {P : ℤ}

/-- **The commutator of `E` with a product of two operators**, if `E` satisfies the commutator formula
`[E, O x c] = ∑_{i<I} C(P,i) O(P+x-i)(u₍ᵢ₎c)` for `c = a, b`. -/
theorem comm_op_op_eq_sum (hcomm : ∀ (x : ℤ) (c : V) (I : ℕ), (∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u c = 0) →
      ∀ w : X, E (O x c w) = O x c (E w) + ∑ i ∈ Finset.range I, genChoose (P : R) i •
        O (P + x - i) (prod (𝕜 := R) i u c) w)
    {a b : V} {I : ℕ} (hIa : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u a = 0)
    (hIb : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u b = 0) (x y : ℤ) (w : X) :
    E (O x a (O y b w)) - O x a (O y b (E w)) = ∑ i ∈ Finset.range I, genChoose (P : R) i •
      (O x a (O (P + y - i) (prod (𝕜 := R) i u b) w) + O (P + x - i) (prod (𝕜 := R) i u a) (O y b w)) := by
  rw [hcomm x a I hIa, hcomm y b I hIb w, map_add, map_sum, add_sub_right_comm, add_sub_cancel_left,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_add]

/-- **The stability of the right side of the Borcherds identity** under the commutator with `E`. -/
theorem bRhs_stable (htr : ∀ (a : V) (w : X), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → O n a w = 0)
    (hcomm : ∀ (x : ℤ) (c : V) (I : ℕ), (∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u c = 0) →
      ∀ w : X, E (O x c w) = O x c (E w) + ∑ i ∈ Finset.range I, genChoose (P : R) i •
        O (P + x - i) (prod (𝕜 := R) i u c) w)
    (p q : Parity) {a b : V} {I : ℕ} (hIa : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u a = 0)
    (hIb : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u b = 0) (m n k : ℤ) (w : X) :
    E (bRhs O p q a b m n k w) - bRhs O p q a b m n k (E w) =
      ∑ i ∈ Finset.range I, genChoose (P : R) i • (bRhs O p q (prod (𝕜 := R) i u a) b (m + P - i) n k w +
        bRhs O p q a (prod (𝕜 := R) i u b) m (n + P - i) k w) := by
  -- one common range `j < B` for all sums over `j`
  have hev : ∀ᶠ j : ℕ in Filter.atTop, ((O (n + j) b w = 0 ∧ O (m + j) a w = 0) ∧
      (O (n + j) b (E w) = 0 ∧ O (m + j) a (E w) = 0)) ∧ ∀ i ∈ Finset.range I,
        O (n + P - i + j) (prod (𝕜 := R) i u b) w = 0 ∧ O (m + P - i + j) (prod (𝕜 := R) i u a) w = 0 :=
    (((eventually_op_eq_zero htr b w n).and (eventually_op_eq_zero htr a w m)).and
      ((eventually_op_eq_zero htr b (E w) n).and (eventually_op_eq_zero htr a (E w) m))).and
      ((Filter.eventually_all_finset _).mpr fun i _ =>
        (eventually_op_eq_zero htr _ w _).and (eventually_op_eq_zero htr _ w _))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  have hsum : ∀ (a' b' : V) (m' n' : ℤ) (w' : X), (∀ j : ℕ, B ≤ j → O (n' + j) b' w' = 0 ∧ O (m' + j) a' w' = 0) →
      bRhs O p q a' b' m' n' k w' = ∑ j ∈ Finset.range B, ((-1 : R) ^ j * genChoose (k : R) j) •
        (O (m' + k - j) a' (O (n' + j) b' w') -
          (intSign R k * Parity.koszulSign R p q) • O (n' + k - j) b' (O (m' + j) a' w')) :=
    fun a' b' m' n' w' h => finiteSum_eq_sum_range fun j hj => by
      rw [(h j hj).1, (h j hj).2, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  have hR := Finset.sum_congr (s₁ := Finset.range I) (f := fun i : ℕ => genChoose (P : R) i •
    (bRhs O p q (prod (𝕜 := R) i u a) b (m + P - i) n k w + bRhs O p q a (prod (𝕜 := R) i u b) m (n + P - i) k w))
    rfl fun i hi => by
      rw [hsum _ b (m + P - i) n w fun j hj => ⟨(hB j hj).1.1.1, ((hB j hj).2 i hi).2⟩,
        hsum a _ m (n + P - i) w fun j hj => ⟨((hB j hj).2 i hi).1, (hB j hj).1.1.2⟩]
  rw [hR, hsum a b m n w fun j hj => (hB j hj).1.1, hsum a b m n (E w) fun j hj => (hB j hj).1.2]
  -- the commutator of `E` with the products of two operators
  rw [map_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ j ∈ Finset.range B, E (((-1 : R) ^ j * genChoose (k : R) j) •
        (O (m + k - j) a (O (n + j) b w) -
          (intSign R k * Parity.koszulSign R p q) • O (n + k - j) b (O (m + j) a w))) -
      ((-1 : R) ^ j * genChoose (k : R) j) • (O (m + k - j) a (O (n + j) b (E w)) -
          (intSign R k * Parity.koszulSign R p q) • O (n + k - j) b (O (m + j) a (E w))) =
      ∑ i ∈ Finset.range I, ((-1 : R) ^ j * genChoose (k : R) j) •
        (genChoose (P : R) i • (O (m + k - j) a (O (P + (n + j) - i) (prod (𝕜 := R) i u b) w) +
          O (P + (m + k - j) - i) (prod (𝕜 := R) i u a) (O (n + j) b w)) -
        (intSign R k * Parity.koszulSign R p q) • (genChoose (P : R) i •
          (O (n + k - j) b (O (P + (m + j) - i) (prod (𝕜 := R) i u a) w) +
            O (P + (n + k - j) - i) (prod (𝕜 := R) i u b) (O (m + j) a w)))) := fun j _ => by
    have h2 := comm_op_op_eq_sum hcomm hIa hIb (m + k - j) (n + j) w
    have h3 := comm_op_op_eq_sum hcomm hIb hIa (n + k - j) (m + j) w
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, ← h2, ← h3, map_smul, map_sub, map_smul]
    module
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show P + (n + j) - i = n + P - i + j by ring, show P + (m + k - j) - i = m + P - i + k - j by ring,
    show P + (m + j) - i = m + P - i + j by ring, show P + (n + k - j) - i = n + P - i + k - j by ring]
  module

/-- **The stability of the left side of the Borcherds identity** under the commutator with `E`. -/
theorem bLhs_stable (hu : proj (𝕜 := R) Parity.even u = u)
    (hcomm : ∀ (x : ℤ) (c : V) (I : ℕ), (∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u c = 0) →
      ∀ w : X, E (O x c w) = O x c (E w) + ∑ i ∈ Finset.range I, genChoose (P : R) i •
        O (P + x - i) (prod (𝕜 := R) i u c) w)
    {p : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) (b : V) {I : ℕ}
    (hIa : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u a = 0) (hIb : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u b = 0)
    (m n k : ℤ) (w : X) :
    E (bLhs O a b m n k w) - bLhs O a b m n k (E w) =
      ∑ i ∈ Finset.range I, genChoose (P : R) i • (bLhs O (prod (𝕜 := R) i u a) b (m + P - i) n k w +
        bLhs O a (prod (𝕜 := R) i u b) m (n + P - i) k w) := by
  -- the bounds of all sums
  obtain ⟨J₀, hJ₀⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b k
  have hev2 : ∀ᶠ i : ℕ in Filter.atTop, ∀ j ∈ Finset.range J₀,
      prod (𝕜 := R) (i : ℤ) u (prod (𝕜 := R) (k + j) a b) = 0 :=
    (Filter.eventually_all_finset _).mpr fun j _ => by
      simpa using eventually_prod_eq_zero (R := R) u (prod (𝕜 := R) (k + j) a b) 0
  obtain ⟨I₂, hI₂⟩ := Filter.eventually_atTop.mp hev2
  have hev3 : ∀ᶠ t : ℕ in Filter.atTop, ∀ l ∈ Finset.range I,
      prod (𝕜 := R) (k + t) (prod (𝕜 := R) l u a) b = 0 ∧ prod (𝕜 := R) (k + t) a (prod (𝕜 := R) l u b) = 0 :=
    (Filter.eventually_all_finset _).mpr fun l _ => (eventually_prod_eq_zero _ _ k).and (eventually_prod_eq_zero _ _ k)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev3
  set B := J₀ + I₂ + T + I with hBdef
  have hB2 : ∀ i : ℕ, B ≤ i → ∀ j : ℕ, prod (𝕜 := R) (i : ℤ) u (prod (𝕜 := R) (k + j) a b) = 0 := fun i hi j => by
    rcases lt_or_ge j J₀ with hj | hj
    · exact hI₂ i (by omega) j (Finset.mem_range.mpr hj)
    · rw [hJ₀ j hj, map_zero]
  have hB3 : ∀ t : ℕ, T ≤ t → ∀ l : ℕ, prod (𝕜 := R) (k + t) (prod (𝕜 := R) l u a) b = 0 := fun t ht l => by
    rcases lt_or_ge l I with hl | hl
    · exact (hT t ht l (Finset.mem_range.mpr hl)).1
    · rw [hIa l hl, map_zero, LinearMap.zero_apply]
  have hB4 : ∀ j : ℕ, T ≤ j → ∀ i : ℕ, prod (𝕜 := R) (k + j) a (prod (𝕜 := R) i u b) = 0 := fun j hj i => by
    rcases lt_or_ge i I with hi | hi
    · exact (hT j hj i (Finset.mem_range.mpr hi)).2
    · rw [hIb i hi, map_zero]
  -- the sums as sums over ranges
  have hL : ∀ w' : X, bLhs O a b m n k w' = ∑ j ∈ Finset.range B, genChoose (m : R) j •
      O (m + n - j) (prod (𝕜 := R) (k + j) a b) w' := fun w' => finiteSum_eq_sum_range fun j hj => by
    rw [hJ₀ j (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  have hR := Finset.sum_congr (s₁ := Finset.range I) (f := fun i : ℕ => genChoose (P : R) i •
    (bLhs O (prod (𝕜 := R) i u a) b (m + P - i) n k w + bLhs O a (prod (𝕜 := R) i u b) m (n + P - i) k w))
    rfl fun i _ => by
      rw [bLhs, bLhs, finiteSum_eq_sum_range (N := T) fun t ht => by
          rw [hB3 t ht i, map_zero, LinearMap.zero_apply, smul_zero],
        finiteSum_eq_sum_range (N := B) fun j hj => by
          rw [hB4 j (by omega) i, map_zero, LinearMap.zero_apply, smul_zero]]
  rw [hR, hL, hL]
  -- the commutator with `E` on the left side
  have h1 : E (∑ j ∈ Finset.range B, genChoose (m : R) j • O (m + n - j) (prod (𝕜 := R) (k + j) a b) w) -
      ∑ j ∈ Finset.range B, genChoose (m : R) j • O (m + n - j) (prod (𝕜 := R) (k + j) a b) (E w) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range B, (genChoose (m : R) j * genChoose (P : R) i) •
        O (P + (m + n - j) - i) (prod (𝕜 := R) i u (prod (𝕜 := R) (k + j) a b)) w := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hcomm _ _ B (fun i hi => hB2 i hi j), smul_add, add_sub_cancel_left, Finset.smul_sum]
    simp only [smul_smul]
  -- the commutator formula in `V` for `u₍ᵢ₎(a₍ₖ₊ⱼ₎b)`
  have h2 : ∀ (i j : ℕ), prod (𝕜 := R) (i : ℤ) u (prod (𝕜 := R) (k + j) a b) =
      prod (𝕜 := R) (k + j) a (prod (𝕜 := R) i u b) + ∑ l ∈ Finset.range I,
        genChoose (i : R) l • prod (𝕜 := R) (i + (k + j) - l) (prod (𝕜 := R) l u a) b := fun i j => by
    have h := (VertexSuperModule.adjoint R V).comm_formula hu ha b (i : ℤ) (k + j)
    rw [Parity.koszulSign_even_left, one_smul, finiteSum_eq_sum_range (N := I) fun l hl => by
      change genChoose _ l • prod (𝕜 := R) _ (prod (𝕜 := R) l u a) b = 0
      rw [hIa l hl, map_zero, LinearMap.zero_apply, smul_zero]] at h
    rw [Int.cast_natCast] at h
    exact h
  rw [h1]
  -- split each term into the part with `u₍ᵢ₎b` and the parts with `u₍ₗ₎a`
  have h3 : ∀ j i : ℕ, (genChoose (m : R) j * genChoose (P : R) i) •
      O (P + (m + n - j) - i) (prod (𝕜 := R) i u (prod (𝕜 := R) (k + j) a b)) w =
      (genChoose (m : R) j * genChoose (P : R) i) • O (P + (m + n - j) - i) (prod (𝕜 := R) (k + j) a
        (prod (𝕜 := R) i u b)) w + ∑ l ∈ Finset.range I,
        (genChoose (m : R) j * genChoose (P : R) i * genChoose (i : R) l) • O (m + P - l + n - ((i - l + j : ℕ) : ℤ))
          (prod (𝕜 := R) (k + ((i - l + j : ℕ) : ℤ)) (prod (𝕜 := R) l u a) b) w := fun j i => by
    rw [h2, map_add, LinearMap.add_apply, smul_add, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_smul]
    rcases lt_or_ge i l with h | h
    · rw [genChoose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero, zero_smul, zero_smul]
    · have e1 : P + (m + n - j) - i = m + P - l + n - ((i - l + j : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h]; ring
      have e2 : (i : ℤ) + (k + j) - l = k + ((i - l + j : ℕ) : ℤ) := by push_cast [Nat.cast_sub h]; ring
      rw [e1, e2]
  simp only [h3, Finset.sum_add_distrib, smul_add]
  rw [add_comm]
  congr 1
  · -- the parts with `u₍ₗ₎a`: Vandermonde's identity
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [sum_range_vandermonde_absorb (m : R) (P : R) l
      (fun t => O (m + P - l + n - t) (prod (𝕜 := R) (k + t) (prod (𝕜 := R) l u a) b) w)
      (fun t ht => by rw [hB3 t ht l, map_zero, LinearMap.zero_apply])
      (by have := Finset.mem_range.mp hl; omega)]
    push_cast
    rfl
  · -- the part with `u₍ᵢ₎b`
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.range_mono (show I ≤ B by omega)) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by
        rw [hIb i (by simpa using hi), map_zero, map_zero, LinearMap.zero_apply, smul_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm, show P + (m + n - j) - i = m + (n + P - i) - j by ring]

/-- **The defect is stable under the commutator with `E`**, if `E` satisfies the commutator formula
`[E, O x c] = ∑ᵢ C(P,i) O(P+x-i)(u₍ᵢ₎c)` and the operators `O` have the truncation property. -/
theorem isDefectStable_of_comm (hu : proj (𝕜 := R) Parity.even u = u)
    (htr : ∀ (a : V) (w : X), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → O n a w = 0)
    (hcomm : ∀ (x : ℤ) (c : V) (I : ℕ), (∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u c = 0) →
      ∀ w : X, E (O x c w) = O x c (E w) + ∑ i ∈ Finset.range I, genChoose (P : R) i •
        O (P + x - i) (prod (𝕜 := R) i u c) w) :
    IsDefectStable O E u P := by
  intro p q a b ha _
  obtain ⟨Ia, hIa⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) u a 0
  obtain ⟨Ib, hIb⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) u b 0
  have hIa' : ∀ i : ℕ, Ia + Ib ≤ i → prod (𝕜 := R) (i : ℤ) u a = 0 := fun i hi => by
    simpa using hIa i (by omega)
  have hIb' : ∀ i : ℕ, Ia + Ib ≤ i → prod (𝕜 := R) (i : ℤ) u b = 0 := fun i hi => by
    simpa using hIb i (by omega)
  refine ⟨Ia + Ib, fun m n k w => ?_⟩
  rw [bDef_eq_bLhs_sub_bRhs, bDef_eq_bLhs_sub_bRhs, map_sub, sub_sub_sub_comm, bLhs_stable hu hcomm ha b hIa' hIb',
    bRhs_stable htr hcomm p q hIa' hIb', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bDef_eq_bLhs_sub_bRhs, bDef_eq_bLhs_sub_bRhs, ← smul_sub]
  congr 1
  abel

end Stability

/-! ### Application to the localization -/

namespace Loc

open W1Infinity.BRST.Cohomology (VertexSuperModule)

variable {M : Type*} [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M) {u : V}
  (hu : proj (𝕜 := R) Parity.even u = u) (P : ℤ) (hnil : IsAdNilpotent R u)

/-- The defect of the module `S` vanishes (its Borcherds identity). -/
theorem bDef_act_eq_zero {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b)
    (m n k : ℤ) (v : M) : bDef (fun n => S.act n) p q a b m n k v = 0 :=
  sub_eq_zero.mpr (S.borcherds v m n k ha hb)

/-- The terms of the left side of the identity vanish for large `j`. -/
theorem exists_lhs_terms_eq_zero (O : ℤ → V →ₗ[R] Module.End R X) (a b : V) (m n k : ℤ) (w : X) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → genChoose (m : R) j • O (m + n - j) (prod (𝕜 := R) (k + j) a b) w = 0 := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
  exact ⟨(N - k).toNat, fun j hj => by rw [hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩

omit [VertexSuperAlgebra R V] in
/-- The terms of the right side of the identity vanish for large `j`, if `O` has the truncation property. -/
theorem exists_rhs_terms_eq_zero (O : ℤ → V →ₗ[R] Module.End R X)
    (htr : ∀ (a : V) (w : X), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → O n a w = 0) (c : R) (a b : V) (m n k : ℤ) (w : X) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ((-1 : R) ^ j * genChoose (k : R) j) •
      (O (m + k - j) a (O (n + j) b w) - c • O (n + k - j) b (O (m + j) a w)) = 0 := by
  obtain ⟨N₁, h₁⟩ := htr b w
  obtain ⟨N₂, h₂⟩ := htr a w
  refine ⟨(N₁ - n).toNat + (N₂ - m).toNat, fun j hj => ?_⟩
  rw [h₁ _ (by omega), h₂ _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **The defect on the image of `M`**: it is the image of the defect of `S`, hence zero. -/
theorem bDef_locActs_locOf {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b)
    (m n k : ℤ) (v : M) : bDef (locActs S hu P hnil) p q a b m n k (locOf _ v) = 0 := by
  have h : bDef (locActs S hu P hnil) p q a b m n k (locOf _ v) =
      locOf (S.act P u) (bDef (fun n => S.act n) p q a b m n k v) := by
    rw [bDef, bDef, map_sub, map_finiteSum _ (exists_lhs_terms_eq_zero _ a b m n k v),
      map_finiteSum _ (exists_rhs_terms_eq_zero _ (fun a w => S.truncation a w) _ a b m n k v)]
    congr 1
    · refine finiteSum_congr fun j => ?_
      rw [map_smul, locActs_locOf]
    · refine finiteSum_congr fun j => ?_
      rw [map_smul, map_sub, map_smul, locActs_locOf, locActs_locOf, locActs_locOf, locActs_locOf]
  rw [h, bDef_act_eq_zero S ha hb, map_zero]

/-- **The commutator formula on the localization**: `[e, a₍ₓ₎] = ∑_{i<I} C(P,i) (u₍ᵢ₎a)₍P+x-i₎` for the extended
modes, if `u₍ᵢ₎a = 0` for `i ≥ I`. -/
theorem locAct_self_locActs (x : ℤ) (c : V) (I : ℕ) (hI : ∀ i : ℕ, I ≤ i → prod (𝕜 := R) (i : ℤ) u c = 0)
    (w : Loc (S.act P u)) :
    locAct _ (adNilSelf (S.act P u)) (locActs S hu P hnil x c w) =
      locActs S hu P hnil x c (locAct _ (adNilSelf (S.act P u)) w) +
        ∑ i ∈ Finset.range I, genChoose (P : R) i • locActs S hu P hnil (P + x - i) (prod (𝕜 := R) i u c) w := by
  -- the commutator in `adNil e` is a combination of modes
  have h : adNilSelf (S.act P u) * actAdNil S hu P hnil x c - actAdNil S hu P hnil x c * adNilSelf (S.act P u) =
      ∑ i ∈ Finset.range I, genChoose (P : R) i • actAdNil S hu P hnil (P + x - i) (prod (𝕜 := R) i u c) := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    have h1 := adOp_act_apply S hu P c x v
    rw [finiteSum_eq_sum_range (N := I) fun i hi => by rw [hI i hi, map_zero, LinearMap.zero_apply, smul_zero],
      adOp_apply] at h1
    simpa [coe_actAdNil] using h1
  have h2 := congrArg (fun y => locAct _ y w) h
  simp only [map_sub, locAct_mul, map_sum, map_smul, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply] at h2
  exact eq_add_of_sub_eq' h2

/-- **The defect of the localized modes is stable under the commutator with `u₍P₎`**: the commutator formula holds on
the localization (`locAct_self_locActs`), so `isDefectStable_of_comm` applies. -/
theorem isDefectStable_locActs :
    IsDefectStable (locActs S hu P hnil) (locAct _ (adNilSelf (S.act P u))) u P :=
  isDefectStable_of_comm hu (exists_loc_act_eq_zero S hu P hnil) (locAct_self_locActs S hu P hnil)

/-- **The Borcherds identity for the localized modes**, from the descent and the stability of the defect. -/
theorem locActs_borcherds {p q : Parity} {a b : V} (w : Loc (S.act P u)) (m n k : ℤ)
    (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) :
    bDef (locActs S hu P hnil) p q a b m n k w = 0 := by
  refine bDef_eq_zero hu hnil (isDefectStable_locActs S hu P hnil) (locAct_self_bijective _).1
    (Set.range (locOf (S.act P u))) ?_ ?_ ha hb m n k w
  · rintro p q a b ha hb m n k _ ⟨v, rfl⟩
    exact bDef_locActs_locOf S hu P hnil ha hb m n k v
  · intro w
    obtain ⟨K, v, hK⟩ := exists_pow_locAct_eq (S.act P u) w
    exact ⟨K, v, by rw [← hK, locAct_pow]⟩

end Loc

end Defect

end W1Infinity.BRST.Twisting
