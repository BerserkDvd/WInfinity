module

public import VertexAlgebraTools.Constructions.DirectProducts

/-!
# The null vectors of a vacuum functional

Let `χ : V → R` be a linear functional on a vertex superalgebra that vanishes on `TV` and on the odd vectors
(`IsEvenFunctional`). For algebras without odd vectors the second condition is empty. An example, over a field, is the
projection to the multiples of the vacuum, if `V` is graded by nonnegative weights and the vectors of weight zero are
the multiples of the vacuum. The null vectors are the elements of the radical
`rad χ = {v | χ(b₍ₙ₎v) = 0 for all b, n}`. They form a two-sided ideal (`prod_mem_rad_left`, `prod_mem_rad_right`) that
contains the even and the odd part of each of its elements (`proj_mem_rad`).

*Comparison of two vertex superalgebras* (`radGraph`). Let `W` be a second vertex superalgebra with a functional `ψ` and
without null vectors. Let `D ⊆ V × W` be a subspace that contains the vacuum, is closed under all products and projects
onto `W`, such that `χ(x) = ψ(y)` for all `(x, y) ∈ D` (`FunctionalMatching`). If every vector of `V` is the sum of a
null vector and of the first component of an element of `D`, then there is a linear map `V → W` that preserves the
vacuum and all products. Its graph consists of the pairs `(x + n, y)` with `(x, y) ∈ D` and a null vector `n`. If `D`
contains the even and the odd part of each of its elements, then so does this graph (`radExtend_proj_mem`), and the map
is a homomorphism of vertex superalgebras. No quotient is formed in this construction.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-! ### Associativity -/

variable (R) in
/-- The span of the vectors `c₍ₖ₎ v` for all `c` and `k`. -/
def modeOrbit (v : V) : Submodule R V := Submodule.span R {x | ∃ (c : V) (k : ℤ), x = prod (𝕜 := R) k c v}

/-- The products `c₍ₖ₎v` belong to the span `modeOrbit R v`. -/
theorem prod_mem_modeOrbit (c v : V) (k : ℤ) : prod (𝕜 := R) k c v ∈ modeOrbit R v :=
  Submodule.subset_span ⟨c, k, rfl⟩

/-- Associativity for vectors `a` and `b` that are even or odd.

If `b₍ₚ₊ⱼ₎v = 0` for all `j ≥ 0`, then the Borcherds identity with the indices `(p, m, n - p)` expresses `b₍ₙ₎(a₍ₘ₎v)`
by vectors `c₍ₖ₎v` and by the vectors `b₍ₙ₋ⱼ₎(a₍ₘ₊ⱼ₎v)` with `j ≥ 1`. So the claim follows by downward induction on `m`.
-/
private theorem prod_prod_mem_orbit_of_homogeneous {q r : Parity} {a b : V} (ha : proj (𝕜 := R) q a = a)
    (hb : proj (𝕜 := R) r b = b) (v : V) (m n : ℤ) : prod (𝕜 := R) n b (prod (𝕜 := R) m a v) ∈ modeOrbit R v := by
  obtain ⟨p, hp⟩ := truncation (𝕜 := R) b v
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) a v
  have key : ∀ (t : ℕ) (m n : ℤ), N - t ≤ m → prod (𝕜 := R) n b (prod (𝕜 := R) m a v) ∈ modeOrbit R v := fun t => by
    induction t with
    | zero =>
      intro m n hm
      rw [hN m (by omega), map_zero]
      exact zero_mem _
    | succ t ih =>
      intro m n hm
      have h := borcherds (𝕜 := R) v p m (n - p) hb ha
      have h0 : ∀ j : ℕ, prod (𝕜 := R) (p + j) b v = 0 := fun j => hp _ (by omega)
      simp only [h0, map_zero, smul_zero, sub_zero, add_sub_cancel] at h
      have h1 : finiteSum (fun j => ((-1 : R) ^ j * genChoose ((n - p : ℤ) : R) j) •
          prod (𝕜 := R) (n - j) b (prod (𝕜 := R) (m + j) a v)) ∈ modeOrbit R v := by
        rw [← h]
        exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (prod_mem_modeOrbit _ _ _)
      rw [finiteSum_eq_sum_range (N := N + t + 2) fun j hj => by rw [hN _ (by omega), map_zero, smul_zero],
        Finset.sum_range_succ', Submodule.add_mem_iff_right _ (sum_mem fun j _ => Submodule.smul_mem _ _
          (ih _ _ (by push_cast; omega)))] at h1
      simpa using h1
  exact key (N - m).toNat m n (by omega)

/-- **Associativity.** `b₍ₙ₎(a₍ₘ₎v)` is a combination of vectors `c₍ₖ₎v`. -/
theorem prod_prod_mem_modeOrbit (a b v : V) (m n : ℤ) :
    prod (𝕜 := R) n b (prod (𝕜 := R) m a v) ∈ modeOrbit R v := by
  have h (q r : Parity) := prod_prod_mem_orbit_of_homogeneous (proj_self (𝕜 := R) q a) (proj_self r b) v m n
  rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b]
  simp only [map_add, LinearMap.add_apply]
  exact add_mem (add_mem (h _ _) (h _ _)) (add_mem (h _ _) (h _ _))

/-! ### The null vectors -/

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

/-- If `χ(Tw) = 0` for all vectors `w`, then the derivatives of null vectors are null vectors. -/
theorem T_mem_rad (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V} (hv : v ∈ rad χ) :
    T (𝕜 := R) v ∈ rad χ := by
  intro b n
  rw [prod_T_right, map_add, hχ, map_smul, hv, smul_zero, add_zero]

/-! ### Skew symmetry and the parity -/

/-- If `χ` kills derivatives, then `χ(a₍ₙ₎b) = (-1)^{|a||b|} (-1)^(n+1) χ(b₍ₙ₎a)` for vectors `a` and `b` that are even
or odd. -/
theorem apply_prod_skew_of_homogeneous (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {p q : Parity} {a b : V}
    (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (n : ℤ) :
    χ (prod (𝕜 := R) n a b) = Parity.koszulSign R p q * (intSign R (n + 1) * χ (prod (𝕜 := R) n b a)) := by
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) b a n
  rw [skew_symmetry n ha hb, map_smul, smul_eq_mul, map_finiteSum_add χ ⟨N, fun j hj => by
    rw [hN j hj, Function.iterate_fixed (map_zero _), smul_zero]⟩, finiteSum_eq_single 0 fun j hj => ?_]
  · simp
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [map_smul, Function.iterate_succ_apply', hχ, smul_zero]

/-- `χ(a₍ₙ₎b) = (-1)^(n+1) χ(b₍ₙ₎a)` if `χ` kills derivatives, in an algebra without odd vectors. -/
theorem apply_prod_skew [AllEven R V] (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (a b : V) (n : ℤ) :
    χ (prod (𝕜 := R) n a b) = intSign R (n + 1) * χ (prod (𝕜 := R) n b a) := by
  simpa using apply_prod_skew_of_homogeneous hχ (AllEven.proj_even_eq a) (AllEven.proj_even_eq b) n

variable [IsEvenFunctional χ]

/-- An even functional takes only the parts of the same parity into account: `χ((a_q)₍ₙ₎b) = χ(a₍ₙ₎b_q)`, where `a_q`
and `b_q` are the parts of the parity `q`. -/
theorem apply_prod_proj (n : ℤ) (q : Parity) (a b : V) :
    χ (prod (𝕜 := R) n (proj (𝕜 := R) q a) b) = χ (prod (𝕜 := R) n a (proj (𝕜 := R) q b)) := by
  -- the products of two parts of different parities are odd
  have h {r s : Parity} (hrs : r + s = .odd) : χ (prod (𝕜 := R) n (proj (𝕜 := R) r a) (proj (𝕜 := R) s b)) = 0 := by
    rw [← proj_prod, hrs, IsEvenFunctional.apply_odd]
  conv_lhs => rw [← proj_add (𝕜 := R) b]
  conv_rhs => rw [← proj_add (𝕜 := R) a]
  simp only [map_add, LinearMap.add_apply]
  cases q
  · rw [h (r := .even) rfl, h (r := .odd) rfl]
  · rw [h (r := .even) rfl, h (r := .odd) rfl, add_comm]

/-- The even and the odd part of a null vector of an even functional are null vectors. -/
theorem proj_mem_rad {v : V} (hv : v ∈ rad χ) (q : Parity) : proj (𝕜 := R) q v ∈ rad χ :=
  fun b n => (apply_prod_proj n q b v).symm.trans (hv _ n)

instance : IsParityStable (rad χ) := ⟨fun q _ hv => proj_mem_rad hv q⟩

/-- If `χ` is even and `χ(Tw) = 0` for all vectors `w`, then the radical is also stable under all products from the
right: if `v` belongs to `rad χ`, then so does `v₍ₘ₎a` for all vectors `a` and all integers `m`. This follows from the
statement for the left side by skew symmetry. -/
theorem prod_mem_rad_right (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V} (hv : v ∈ rad χ) (a : V)
    (m : ℤ) : prod (𝕜 := R) m v a ∈ rad χ := by
  have hT : Set.MapsTo (T (𝕜 := R)) (rad χ : Set V) (rad χ) := fun _ => T_mem_rad hχ
  have h (q r : Parity) : prod (𝕜 := R) m (proj (𝕜 := R) q v) (proj (𝕜 := R) r a) ∈ rad χ := by
    rw [skew_symmetry m (proj_self q v) (proj_self r a)]
    exact Submodule.smul_mem _ _ (finiteSum_mem _ fun j => Submodule.smul_mem _ _
      (hT.iterate j (prod_mem_rad_left (proj_mem_rad hv q) _ _)))
  rw [← proj_add (𝕜 := R) v, ← proj_add (𝕜 := R) a]
  simp only [map_add, LinearMap.add_apply]
  exact add_mem (add_mem (h _ _) (h _ _)) (add_mem (h _ _) (h _ _))

/-- To lie in the radical it is enough that all `v₍ₙ₎b` are killed by `χ`. -/
theorem mem_rad_of_left (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) {v : V}
    (h : ∀ (b : V) (n : ℤ), χ (prod (𝕜 := R) n v b) = 0) : v ∈ rad χ := fun b n => by
  have h1 (q : Parity) : χ (prod (𝕜 := R) n (proj (𝕜 := R) q b) v) = 0 := by
    rw [← proj_self q b, apply_prod_proj, apply_prod_skew_of_homogeneous hχ (proj_self q b) (proj_self q v),
      apply_prod_proj, h, mul_zero, mul_zero]
  rw [← proj_add (𝕜 := R) b, map_add, LinearMap.add_apply, map_add, h1, h1, add_zero]

end Rad

/-! ### Comparison modulo the radical -/

section Compare

variable {χ : V →ₗ[R] R} {ψ : W →ₗ[R] R}

/-- A subalgebra `D` of `V × W` on which the two vacuum functionals agree and whose projection to `W` is onto. -/
structure FunctionalMatching (D : Submodule R (V × W)) (χ : V →ₗ[R] R) (ψ : W →ₗ[R] R) : Prop where
  /-- The vacuum belongs to `D`. -/
  vac_mem : vac (𝕜 := R) (V := V × W) ∈ D
  /-- The subspace `D` is closed under all products. -/
  prod_mem : ∀ (n : ℤ) (x y : V × W), x ∈ D → y ∈ D → prod (𝕜 := R) n x y ∈ D
  /-- The two functionals have the same value on the components of every element of `D`. -/
  agree : ∀ x ∈ D, χ x.1 = ψ x.2
  /-- Every vector of `W` is the second component of an element of `D`. -/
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

omit [VertexSuperAlgebra R W] in
/-- The subspace `D` is contained in `radExtend D χ`. -/
theorem le_radExtend (D : Submodule R (V × W)) (χ : V →ₗ[R] R) : D ≤ radExtend D χ :=
  fun p hp => ⟨p.1, hp, by rw [sub_self]; exact zero_mem _⟩

omit [VertexSuperAlgebra R W] in
/-- The pairs `(v, 0)` with a null vector `v` belong to `radExtend D χ`. -/
theorem rad_mem_radExtend (D : Submodule R (V × W)) {v : V} (hv : v ∈ rad χ) :
    (v, (0 : W)) ∈ radExtend D χ := ⟨0, D.zero_mem, by rwa [sub_zero]⟩

variable [IsEvenFunctional χ]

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

/-- `radExtend D χ` contains the even and the odd part of each of its elements if `D` does. -/
theorem radExtend_proj_mem {D : Submodule R (V × W)}
    (hD : ∀ (q : Parity) (x : V × W), x ∈ D → proj (𝕜 := R) q x ∈ D) (q : Parity) (x : V × W)
    (hx : x ∈ radExtend D χ) : proj (𝕜 := R) q x ∈ radExtend D χ := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨proj (𝕜 := R) q y, hD q _ hy, ?_⟩
  rw [proj_pair, ← map_sub]
  exact proj_mem_rad hxy q

/-- **Comparison theorem.** Suppose the vacuum functionals agree on `D`, the second projection of `D` is onto, and `W`
has zero radical. If every `x : V` occurs in `radExtend D χ`, then `radExtend D χ` is the graph of a linear map `V → W`
that preserves the vacuum and all products. -/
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
