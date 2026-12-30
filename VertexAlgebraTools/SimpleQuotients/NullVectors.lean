module

public import VertexAlgebraTools.Constructions.DirectProducts

/-!
# The null vectors of a vacuum functional

Let `χ : V → R` be a linear functional on a vertex algebra that vanishes on `TV`, for example the projection to the
multiples of the vacuum, if `V` is graded by nonnegative weights and the vectors of weight zero are the multiples of the
vacuum. The null vectors are the elements of the radical `rad χ = {v | χ(b₍ₙ₎v) = 0 for all b, n}`. They form a
two-sided ideal (`prod_mem_rad_left`, `prod_mem_rad_right`).

*Comparison of two vertex algebras* (`radGraph`). Let `W` be a second vertex algebra with a functional `ψ` and without
null vectors. Let `D ⊆ V × W` be a subspace that contains the vacuum, is closed under all products and projects onto
`W`, such that `χ(x) = ψ(y)` for all `(x, y) ∈ D` (`FunctionalMatching`). If every vector of `V` is the sum of a null
vector and of the first component of an element of `D`, then there is a homomorphism `V → W`. Its graph consists of the
pairs `(x + n, y)` with `(x, y) ∈ D` and a null vector `n`. No quotient is formed in this construction.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]

variable (R) in
/-- The span of the vectors `c₍ₖ₎ v` for all `c` and `k`. -/
def modeOrbit (v : V) : Submodule R V := Submodule.span R {x | ∃ (c : V) (k : ℤ), x = prod (𝕜 := R) k c v}

theorem prod_mem_modeOrbit (c v : V) (k : ℤ) : prod (𝕜 := R) k c v ∈ modeOrbit R v :=
  Submodule.subset_span ⟨c, k, rfl⟩

/-- **Associativity.** `b₍ₙ₎(a₍ₘ₎v)` is a combination of vectors `c₍ₖ₎v`. -/
theorem prod_prod_mem_modeOrbit (a b v : V) (m n : ℤ) :
    prod (𝕜 := R) n b (prod (𝕜 := R) m a v) ∈ modeOrbit R v := by
  obtain ⟨M, hM⟩ := truncation (𝕜 := R) a v
  obtain ⟨p, hp⟩ := truncation (𝕜 := R) b v
  -- downward induction on `m`, starting from `M`
  have key : ∀ (t : ℕ) (m n : ℤ), (M : ℤ) - t ≤ m →
      prod (𝕜 := R) n b (prod (𝕜 := R) m a v) ∈ modeOrbit R v := by
    intro t
    induction t with
    | zero => intro m n hm; rw [hM m (by omega), map_zero]; exact zero_mem _
    | succ t ih =>
      intro m n hm
      by_cases h0 : (M : ℤ) - t ≤ m
      · exact ih m n h0
      have h := borcherds (𝕜 := R) (p := Parity.even) (q := Parity.even) v p m (n - p)
        (VertexAlgebra.proj_even_eq b) (VertexAlgebra.proj_even_eq a)
      simp only [Parity.koszulSign_even_left, mul_one] at h
      have hL : finiteSum (fun j => genChoose ((p : ℤ) : R) j •
          prod (𝕜 := R) (p + m - j) (prod (𝕜 := R) (n - p + j) b a) v) ∈ modeOrbit R v :=
        finiteSum_mem _ fun j => Submodule.smul_mem _ _ (prod_mem_modeOrbit _ _ _)
      rw [h] at hL
      obtain ⟨N, hN⟩ := borcherdsR_eventually (prod (𝕜 := R)) (truncation (𝕜 := R)) b a v p m (n - p)
      have hN' : ∀ j : ℕ, N + 1 ≤ j → ((-1 : R) ^ j * genChoose ((n - p : ℤ) : R) j) •
          (prod (𝕜 := R) (p + (n - p) - j) b (prod (𝕜 := R) (m + j) a v) -
            intSign R (n - p) • prod (𝕜 := R) (m + (n - p) - j) a (prod (𝕜 := R) (p + j) b v)) = 0 :=
        fun j hj => hN j (by omega)
      rw [finiteSum_eq_sum_range hN', Finset.sum_range_succ'] at hL
      have hrest : ∑ j ∈ Finset.range N, ((-1 : R) ^ (j + 1) * genChoose ((n - p : ℤ) : R) (j + 1)) •
          (prod (𝕜 := R) (p + (n - p) - (j + 1 : ℕ)) b (prod (𝕜 := R) (m + (j + 1 : ℕ)) a v) -
            intSign R (n - p) • prod (𝕜 := R) (m + (n - p) - (j + 1 : ℕ)) a
              (prod (𝕜 := R) (p + (j + 1 : ℕ)) b v)) ∈ modeOrbit R v := by
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (sub_mem ?_ ?_)
        · exact ih _ _ (by push_cast; omega)
        · rw [hp _ (by push_cast; omega), map_zero, smul_zero]; exact zero_mem _
      have h1 := (Submodule.add_mem_iff_right _ hrest).mp hL
      rw [hp _ (by push_cast; omega), map_zero, smul_zero, sub_zero, pow_zero, genChoose_zero_right,
        mul_one, one_smul] at h1
      have e1 : (p : ℤ) + (n - p) - ((0 : ℕ) : ℤ) = n := by push_cast; omega
      have e2 : m + ((0 : ℕ) : ℤ) = m := by push_cast; omega
      rwa [e1, e2] at h1
  exact key (M - m).toNat m n (by omega)

/-- The radical of a functional `χ`: the space of the null vectors, that is of the vectors `v` with `χ(b₍ₙ₎v) = 0` for
all vectors `b` and all integers `n`. -/
def rad (χ : V →ₗ[R] R) : Submodule R V where
  carrier := {v | ∀ (b : V) (n : ℤ), χ (prod (𝕜 := R) n b v) = 0}
  add_mem' hx hy b n := by rw [map_add, map_add, hx b n, hy b n, add_zero]
  zero_mem' b n := by rw [map_zero, map_zero]
  smul_mem' c x hx b n := by rw [map_smul, map_smul, hx b n, smul_zero]

/-- A vector `v` belongs to `rad χ` if and only if `χ(b₍ₙ₎v) = 0` for all vectors `b` and all integers `n`. This is the
definition. -/
theorem mem_rad {χ : V →ₗ[R] R} {v : V} :
    v ∈ rad χ ↔ ∀ (b : V) (n : ℤ), χ (prod (𝕜 := R) n b v) = 0 := Iff.rfl

section Rad

variable {χ : V →ₗ[R] R}

/-- The functional `χ` vanishes on its null vectors. -/
theorem apply_eq_zero_of_mem_rad {v : V} (hv : v ∈ rad χ) : χ v = 0 := by
  have h := hv (vac (𝕜 := R)) (-1)
  rwa [vac_neg_one] at h

/-- The radical is stable under all products from the left: if `v` belongs to `rad χ`, then so does `a₍ₘ₎v` for all
vectors `a` and all integers `m`. This holds for every functional `χ`. -/
theorem prod_mem_rad_left {v : V} (hv : v ∈ rad χ) (a : V) (m : ℤ) :
    prod (𝕜 := R) m a v ∈ rad χ := by
  intro b n
  have h := prod_prod_mem_modeOrbit (R := R) a b v m n
  have hle : modeOrbit R v ≤ LinearMap.ker χ := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨c, k, rfl⟩
    exact hv c k
  exact hle h

theorem T_mem_rad (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V} (hv : v ∈ rad χ) :
    T (𝕜 := R) v ∈ rad χ := by
  intro b n
  rw [prod_T_right, map_add, hχ, map_smul, hv, smul_zero, add_zero]

/-- If `χ(Tw) = 0` for all vectors `w`, then the radical is also stable under all products from the right: if `v`
belongs to `rad χ`, then so does `v₍ₘ₎a` for all vectors `a` and all integers `m`. This follows from the statement for
the left side by skew symmetry. -/
theorem prod_mem_rad_right (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V} (hv : v ∈ rad χ) (a : V)
    (m : ℤ) : prod (𝕜 := R) m v a ∈ rad χ := by
  rw [skew_formula]
  have key : ∀ (k : ℕ) (w : V), w ∈ rad χ → ((T (𝕜 := R))^[k]) w ∈ rad χ := by
    intro k w hw
    induction k with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact T_mem_rad hχ ih
  exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (key _ _ (prod_mem_rad_left hv a _))

/-- `χ(a₍ₙ₎b) = (-1)^(n+1) χ(b₍ₙ₎a)` if `χ` kills derivatives. -/
theorem apply_prod_skew (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (a b : V) (n : ℤ) :
    χ (prod (𝕜 := R) n a b) = intSign R (n + 1) * χ (prod (𝕜 := R) n b a) := by
  rw [skew_formula, map_finiteSum_add χ]
  · have h : ∀ j : ℕ, 1 ≤ j → χ ((intSign R (n + 1 + j) * invFact R j) •
        ((T (𝕜 := R))^[j]) (prod (𝕜 := R) (n + j) b a)) = 0 := by
      intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [map_smul, Function.iterate_succ_apply', hχ, smul_zero]
    rw [finiteSum_eq_sum_range h, Finset.sum_range_one, map_smul, invFact_zero, mul_one,
      Nat.cast_zero, add_zero, add_zero, Function.iterate_zero_apply, smul_eq_mul]
  · obtain ⟨N, hN⟩ := truncation (𝕜 := R) b a
    refine ⟨(N - n).toNat, fun j hj => ?_⟩
    have h0 : ∀ k : ℕ, ((T (𝕜 := R))^[k]) (0 : V) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hN _ (by omega), h0, smul_zero]

/-- To lie in the radical it is enough that all `v₍ₙ₎b` are killed by `χ`. -/
theorem mem_rad_of_left (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V}
    (h : ∀ (b : V) (n : ℤ), χ (prod (𝕜 := R) n v b) = 0) : v ∈ rad χ := fun b n => by
  rw [apply_prod_skew hχ, h, mul_zero]

end Rad

/-! ### Comparison modulo the radical -/

section Compare

variable {χ : V →ₗ[R] R} {ψ : W →ₗ[R] R}

/-- A subalgebra `D` of `V × W` on which the two vacuum functionals agree and whose projection to `W` is onto. -/
structure FunctionalMatching (D : Submodule R (V × W)) (χ : V →ₗ[R] R) (ψ : W →ₗ[R] R) : Prop where
  vac_mem : vac (𝕜 := R) (V := V × W) ∈ D
  prod_mem : ∀ (n : ℤ) (x y : V × W), x ∈ D → y ∈ D → prod (𝕜 := R) n x y ∈ D
  agree : ∀ x ∈ D, χ x.1 = ψ x.2
  onto : ∀ y : W, ∃ x : V, (x, y) ∈ D

/-- Pairs `(x, y)` such that `x` agrees modulo `rad χ` with a partner of `y` in `D`. -/
def radExtend (D : Submodule R (V × W)) (χ : V →ₗ[R] R) : Submodule R (V × W) where
  carrier := {p | ∃ x, (x, p.2) ∈ D ∧ p.1 - x ∈ rad χ}
  add_mem' := by
    rintro p q ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    refine ⟨x + y, D.add_mem hx hy, ?_⟩
    have h : (p + q).1 - (x + y) = (p.1 - x) + (q.1 - y) := by rw [Prod.fst_add]; abel
    rw [h]; exact add_mem hx' hy'
  zero_mem' := ⟨0, D.zero_mem, by rw [Prod.fst_zero, sub_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro c p ⟨x, hx, hx'⟩
    refine ⟨c • x, D.smul_mem c hx, ?_⟩
    rw [Prod.smul_fst, ← smul_sub]; exact Submodule.smul_mem _ c hx'

omit [VertexAlgebra R W] in
theorem le_radExtend (D : Submodule R (V × W)) (χ : V →ₗ[R] R) : D ≤ radExtend D χ :=
  fun p hp => ⟨p.1, hp, by rw [sub_self]; exact zero_mem _⟩

omit [VertexAlgebra R W] in
theorem rad_mem_radExtend (D : Submodule R (V × W)) {v : V} (hv : v ∈ rad χ) :
    (v, (0 : W)) ∈ radExtend D χ := ⟨0, D.zero_mem, by rwa [sub_zero]⟩

/-- `radExtend D χ` is closed under products if `D` is. -/
theorem radExtend_prod_mem {D : Submodule R (V × W)}
    (hD : ∀ (n : ℤ) (x y : V × W), x ∈ D → y ∈ D → prod (𝕜 := R) n x y ∈ D)
    (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (n : ℤ) (p q : V × W) (hp : p ∈ radExtend D χ)
    (hq : q ∈ radExtend D χ) : prod (𝕜 := R) n p q ∈ radExtend D χ := by
  obtain ⟨x, hx, hx'⟩ := hp
  obtain ⟨y, hy, hy'⟩ := hq
  refine ⟨prod (𝕜 := R) n x y, hD n _ _ hx hy, ?_⟩
  have e : (prod (𝕜 := R) n p q).1 - prod (𝕜 := R) n x y =
      prod (𝕜 := R) n (p.1 - x) q.1 + prod (𝕜 := R) n x (q.1 - y) := by
    rw [prod_pair, map_sub, map_sub, LinearMap.sub_apply]; abel
  rw [e]
  exact add_mem (prod_mem_rad_right hχ hx' _ _) (prod_mem_rad_left hy' _ _)

/-- **Comparison theorem.** Suppose the vacuum functionals agree on `D`, the second projection of
`D` is onto, and `W` has zero radical. If every `x : V` occurs in `radExtend D χ`, then
`radExtend D χ` is the graph of a homomorphism `V → W`. -/
theorem radGraph {D : Submodule R (V × W)} (h : FunctionalMatching D χ ψ)
    (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (hψ : ∀ y ∈ rad ψ, y = 0)
    (hs : ∀ x : V, ∃ y : W, (x, y) ∈ radExtend D χ) : IsGraph (radExtend D χ) where
  vac_mem := le_radExtend D χ h.vac_mem
  prod_mem := radExtend_prod_mem h.prod_mem hχ
  surj := hs
  zero := by
    rintro y ⟨x, hx, hx'⟩
    have hx0 : x ∈ rad χ := by
      have := Submodule.neg_mem _ hx'
      rwa [neg_sub, sub_zero] at this
    refine hψ y fun w n => ?_
    obtain ⟨z, hz⟩ := h.onto w
    exact (h.agree _ (h.prod_mem n _ _ hz hx)).symm.trans (hx0 z n)

end Compare

end VertexAlgebraTools
