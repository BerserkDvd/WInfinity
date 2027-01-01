module

public import W1Infinity.Boxes.Corners.CornerKernel
public import VertexAlgebraTools.SimpleQuotients.Simplicity

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The quotients of `W_{1+∞}` are the corner algebras

`YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃` is the corner algebra `Y_{N₁N₂N₃}` as a vertex algebra: the image of `W_{1+∞}` in `N₁ +
N₂ + N₃` free bosons of the three kinds (`cornerAlgebra`). `toY` is the homomorphism from `W_{1+∞}` onto it.

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`.

* `IsIdeal.existsUnique_corner`: every ideal of `W_{1+∞}` of any level, except zero and the whole algebra, is the
  kernel of a homomorphism `u_s ↦ u_s` onto a corner algebra `Y_{N₁N₂N₃}`, for exactly one triple `(N₁, N₂, N₃)`. So
  the quotients of `W_{1+∞}` are zero, `W_{1+∞}` itself and the corner algebras.
* `isSimpleVertexAlgebra_YAlgebra_iff`: `Y_{N₁N₂N₃}` is simple if and only if one of the numbers `N₁`, `N₂`, `N₃` is
  zero.
* `exists_simpleQuotient_equiv_corner`: in this case it is the quotient of `W_{1+∞}` by its null vectors.
* `exists_simpleQuotient_equiv_of_not_isSimple`: at every level the simple quotient of `W_{1+∞}` is `W_{1+∞}` or one
  of these algebras.
* `exists_corner_tower`: there are surjective homomorphisms `Y_{N₁+k,N₂+k,N₃+k} → Y_{N₁N₂N₃}`.

All this follows from the list of the ideals (`isIdeal_iff`), from the kernel of the realization (`ker_corner`), and
from two general statements. Two surjective homomorphisms with the same kernel have isomorphic targets
(`exists_equiv_of_ker_eq`). A quotient of `W_{1+∞}` is simple if and only if one divides by the space of all null
vectors, which is the largest proper ideal (`isSimpleVertexAlgebra_iff_ker_eq_rad`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Simple quotients -/

namespace W1Inf

open GeneratingFunctions

/-- The preimage of an ideal under a homomorphism is an ideal. -/
theorem isIdeal_comap {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {A : Type*} [AddCommGroup A] [Module R A]
    [VertexAlgebra R A] (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) {I : Submodule R A}
    (hI : ∀ (a : A) (n : ℤ) (x : A), x ∈ I → prod (𝕜 := R) n a x ∈ I) : IsIdeal (I.comap φ.toLinearMap) :=
  fun a n x hx => by
    change φ (prod (𝕜 := R) n a x) ∈ I
    rw [VertexAlgHom.map_prod]
    exact hI _ _ _ hx

/-- **The simple quotients of `W_{1+∞}`.** Let `φ` be a homomorphism from `W_{1+∞}` onto a vertex algebra `A ≠ 0`. Then
`A` is simple if and only if the kernel of `φ` is the space of all null vectors, the largest proper ideal. -/
theorem isSimpleVertexAlgebra_iff_ker_eq_rad {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {A : Type*}
    [AddCommGroup A] [Module K A] [VertexAlgebra K A] [Nontrivial A] {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A}
    (hφ : Function.Surjective φ) :
    IsSimpleVertexAlgebra K A ↔ LinearMap.ker φ.toLinearMap = rad (vacCoeff K ε₁ ε₂ ψ) :=
  VertexAlgebraTools.isSimpleVertexAlgebra_iff_of_le_rad vac_notMem_rad (fun _ hJ hvac => IsIdeal.le_rad hJ hvac) hφ

/-! ### The corner algebra as a vertex algebra -/

section YAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ε₃ : Rˣ) (h : (ε₁ : R) + ε₂ + ε₃ = 0) (N₁ N₂ N₃ : ℕ)

/-- The vertex algebra `Y_{N₁N₂N₃}`: the image of `W_{1+∞}` in `N₁ + N₂ + N₃` bosons of the three kinds. -/
def YAlgebra : Type _ := (cornerAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃).carrier

instance : AddCommGroup (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) :=
  inferInstanceAs (AddCommGroup (cornerAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃).carrier)

instance : Module R (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) :=
  inferInstanceAs (Module R (cornerAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃).carrier)

/-- `Y_{N₁N₂N₃}` is a vertex subalgebra of the algebra of the bosons. -/
instance : VertexAlgebra R (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) :=
  inferInstanceAs (VertexAlgebra R (cornerAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃).carrier)

/-- The homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}`. -/
def toY : VertexAlgHom R (W1Inf R (ε₁ : R) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) :=
  IsVertexHom.toHom (φ := (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap.codRestrict
      (cornerAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃).carrier fun x => ⟨x, trivial, rfl⟩)
    ⟨Subtype.ext (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).map_vac,
      fun n a b => Subtype.ext ((corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).map_prod n a b)⟩

/-- The homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}` is surjective. -/
theorem toY_surjective : Function.Surjective (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃) := by
  rintro ⟨_, x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- The kernel of the homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}` is the kernel of the realization in bosons. -/
theorem ker_toY : LinearMap.ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap =
    LinearMap.ker (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap := LinearMap.ker_codRestrict _ _ _

end YAlgebra

/-! ### Corner algebras as quotients -/

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0)
  (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂]) {ψ : K}

/-- The corner algebras are not zero. -/
instance instNontrivialYAlgebra (N₁ N₂ N₃ : ℕ) : Nontrivial (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) :=
  ⟨toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (vac (𝕜 := K)), 0, fun h0 =>
    vac_notMem_ker (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃) (ker_toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ ▸ LinearMap.mem_ker.mpr h0)⟩

/-- If `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)`, the algebra of level `ψ` has a homomorphism onto the corner algebra `Y_{N₁N₂N₃}`
that maps `u_s` to `u_s`, and `J`, `T`, `V` to `J`, `T`, `V`. Its kernel is the ideal of the box `(N₁, N₂, N₃)`. -/
theorem exists_hom_corner {N₁ N₂ N₃ : ℕ} (hN : sigma₃ (ε₁ : K) ε₂ * ψ + boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] = 0) :
    ∃ φ : VertexAlgHom K (W1Inf K (ε₁ : K) ε₂ ψ) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃),
      Function.Surjective φ ∧
      (∀ s, φ (gen (ε₁ : K) ε₂ ψ s) = toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (gen (ε₁ : K) ε₂ _ s)) ∧
      (∀ i, φ (lowSpin (ε₁ : K) ε₂ ψ i) = toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (lowSpin (ε₁ : K) ε₂ _ i)) ∧
      LinearMap.ker φ.toLinearMap = boxIdeal hε ψ ![N₁, N₂, N₃] := by
  have h1 := sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃
  obtain rfl : cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃ = ψ :=
    mul_left_cancel₀ (sigma₃_ne_zero_of_independent hε) (by linear_combination h1 - hN)
  exact ⟨toY ε₁ ε₂ ε₃ h N₁ N₂ N₃, toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃, fun _ => rfl, fun _ => rfl,
    (ker_toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).trans (ker_corner ε₁ ε₂ ε₃ h hε N₁ N₂ N₃)⟩

/-- A homomorphism from `W_{1+∞}` of level `ψ` to a corner algebra that maps `u_s` to `u_s` exists only if
`σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)`. -/
theorem sigma₃_mul_add_of_hom {N₁ N₂ N₃ : ℕ}
    (φ : VertexAlgHom K (W1Inf K (ε₁ : K) ε₂ ψ) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃))
    (hφ : ∀ s, φ (gen (ε₁ : K) ε₂ ψ s) = toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (gen (ε₁ : K) ε₂ _ s)) :
    sigma₃ (ε₁ : K) ε₂ * ψ + boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] = 0 := by
  -- compare the values of `J₍₁₎J`
  have h1 := congrArg φ (current_one (ε₁ : K) ε₂ ψ)
  have h2 := congrArg (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃) (current_one (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃))
  rw [VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac] at h1 h2
  have h3 : (ψ - cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) • vac (𝕜 := K) (V := YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) = 0 := by
    rw [sub_smul, sub_eq_zero, ← h1, ← h2]
    exact congrArg₂ (fun x y => prod (𝕜 := K) 1 x y) (hφ 0) (hφ 0)
  have h4 : vac (𝕜 := K) (V := YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) ≠ 0 := fun h0 =>
    vac_notMem_ker φ (LinearMap.mem_ker.mpr (φ.map_vac.trans h0))
  rw [sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h4)]
  exact sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃

include hε in
/-- **The corner algebras form towers**: there is a surjective homomorphism from `Y_{N₁+k,N₂+k,N₃+k}` to `Y_{N₁N₂N₃}`
that maps `u_s` to `u_s`. -/
theorem exists_corner_tower (N₁ N₂ N₃ k : ℕ) :
    ∃ φ : VertexAlgHom K (YAlgebra ε₁ ε₂ ε₃ h (N₁ + k) (N₂ + k) (N₃ + k)) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃),
      Function.Surjective φ ∧ ∀ s, φ (toY ε₁ ε₂ ε₃ h (N₁ + k) (N₂ + k) (N₃ + k) (gen (ε₁ : K) ε₂ _ s)) =
        toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (gen (ε₁ : K) ε₂ _ s) := by
  -- both algebras have the same level
  have hN : sigma₃ (ε₁ : K) ε₂ * cornerLevel ε₁ ε₂ ε₃ (N₁ + k) (N₂ + k) (N₃ + k) +
      boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] = 0 := by
    rw [← sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h (N₁ + k) (N₂ + k) (N₃ + k)]
    simp only [boxWeight, eps₃, Matrix.cons_val, Nat.cast_add]
    ring
  obtain ⟨χ, hχ, hgen, _, hker⟩ := exists_hom_corner h hε hN
  obtain ⟨φ, hφ⟩ := exists_hom_of_ker_le (toY_surjective ε₁ ε₂ ε₃ h (N₁ + k) (N₂ + k) (N₃ + k)) (χ := χ) (by
    rw [ker_toY, ker_corner ε₁ ε₂ ε₃ h hε, hker, boxIdeal_le_iff]
    intro i
    fin_cases i <;> exact Nat.le_add_right _ k)
  refine ⟨φ, fun y => ?_, fun s => (hφ _).trans (hgen s)⟩
  obtain ⟨x, rfl⟩ := hχ y
  exact ⟨_, hφ x⟩

include hε in
/-- **The quotients of `W_{1+∞}` are the corner algebras.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Every
ideal of `W_{1+∞}`, except zero and the whole algebra, is the kernel of a homomorphism onto a corner algebra
`Y_{N₁N₂N₃}` that maps `u_s` to `u_s`, for exactly one triple `(N₁, N₂, N₃)`. -/
theorem IsIdeal.existsUnique_corner {I : Submodule K (W1Inf K (ε₁ : K) ε₂ ψ)} (hI : IsIdeal I) (h0 : I ≠ ⊥)
    (h1 : I ≠ ⊤) :
    ∃! N : ℕ × ℕ × ℕ, ∃ φ : VertexAlgHom K (W1Inf K (ε₁ : K) ε₂ ψ) (YAlgebra ε₁ ε₂ ε₃ h N.1 N.2.1 N.2.2),
      Function.Surjective φ ∧
      (∀ s, φ (gen (ε₁ : K) ε₂ ψ s) = toY ε₁ ε₂ ε₃ h N.1 N.2.1 N.2.2 (gen (ε₁ : K) ε₂ _ s)) ∧
      ∀ x, φ x = 0 ↔ x ∈ I := by
  obtain ⟨b, hb, rfl⟩ := (((isIdeal_iff hε).mp hI).resolve_left h0).resolve_left h1
  obtain ⟨N₁, N₂, N₃, rfl⟩ : ∃ N₁ N₂ N₃ : ℕ, b = ![N₁, N₂, N₃] :=
    ⟨b 0, b 1, b 2, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨φ₀, h2, h3, _, h4⟩ := exists_hom_corner h hε hb
  refine ⟨(N₁, N₂, N₃), ⟨φ₀, h2, h3, SetLike.ext_iff.mp h4⟩, ?_⟩
  rintro ⟨M₁, M₂, M₃⟩ ⟨φ, _, hφ, hker⟩
  obtain ⟨φ', _, hφ', _, hker'⟩ := exists_hom_corner h hε (sigma₃_mul_add_of_hom h φ hφ)
  obtain rfl : φ = φ' := hom_ext fun s => (hφ s).trans (hφ' s).symm
  have h5 : boxIdeal hε ψ ![N₁, N₂, N₃] = boxIdeal hε ψ ![M₁, M₂, M₃] := (Submodule.ext hker).symm.trans hker'
  have h6 := le_antisymm ((boxIdeal_le_iff hε).mp h5.le) ((boxIdeal_le_iff hε).mp h5.ge)
  exact Prod.ext (congrFun h6 0) (Prod.ext (congrFun h6 1) (congrFun h6 2))

include hε in
/-- **The corner algebra `Y_{N₁N₂N₃}` is simple if and only if one of the numbers `N₁`, `N₂`, `N₃` is zero.** -/
theorem isSimpleVertexAlgebra_YAlgebra_iff {N₁ N₂ N₃ : ℕ} :
    IsSimpleVertexAlgebra K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) ↔ N₁ = 0 ∨ N₂ = 0 ∨ N₃ = 0 := by
  rw [isSimpleVertexAlgebra_iff_ker_eq_rad (toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃), ker_toY,
    ker_corner_eq_rad_iff ε₁ ε₂ ε₃ h hε]

include hε in
/-- **If one of the numbers `N₁`, `N₂`, `N₃` is zero, the corner algebra is the simple quotient of `W_{1+∞}`.** -/
theorem exists_simpleQuotient_equiv_corner {N₁ N₂ N₃ : ℕ} (h0 : N₁ = 0 ∨ N₂ = 0 ∨ N₃ = 0) :
    ∃ e : VertexAlgEquiv K (SimpleQuotient K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃))
        (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃),
      ∀ x, e (toSimpleQuotient K _ _ _ x) = toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ x := by
  refine exists_equiv_of_ker_eq (VertexIdeal.quot_surjective _) (toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃) ?_
  rw [ker_toY, (ker_corner_eq_rad_iff ε₁ ε₂ ε₃ h hε N₁ N₂ N₃).mpr h0]
  exact Submodule.ker_mkQ _

include hε in
/-- **The simple quotient at every level.** If `W_{1+∞}` of level `ψ` is not simple, its simple quotient is a corner
algebra `Y_{N₁N₂N₃}` where one of the numbers is zero. -/
theorem exists_simpleQuotient_equiv_of_not_isSimple (hψ : ¬ IsSimple K (ε₁ : K) ε₂ ψ) :
    ∃ N₁ N₂ N₃ : ℕ, (N₁ = 0 ∨ N₂ = 0 ∨ N₃ = 0) ∧
      ∃ e : VertexAlgEquiv K (SimpleQuotient K (ε₁ : K) ε₂ ψ) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃),
        ∀ s, e (toSimpleQuotient K _ _ _ (gen (ε₁ : K) ε₂ ψ s)) =
          toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ (gen (ε₁ : K) ε₂ _ s) := by
  -- the space of null vectors is an ideal, so it is the kernel of a homomorphism onto a corner algebra
  obtain ⟨⟨N₁, N₂, N₃⟩, ⟨φ, hφ, hgen, hker⟩, _⟩ := (rad_isIdeal (ε₁ : K) ε₂ ψ).existsUnique_corner h hε
    (fun h0 => hψ (isSimple_iff.mpr fun x hx => (Submodule.mem_bot K).mp (h0 ▸ hx)))
    fun h1 => vac_notMem_rad (h1 ▸ Submodule.mem_top)
  replace hker := Submodule.ext (p := LinearMap.ker φ.toLinearMap) hker
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq (φ := toSimpleQuotient K (ε₁ : K) ε₂ ψ) (VertexIdeal.quot_surjective _) hφ
    ((Submodule.ker_mkQ _).trans hker.symm)
  exact ⟨N₁, N₂, N₃, (isSimpleVertexAlgebra_YAlgebra_iff h hε).mp ((isSimpleVertexAlgebra_iff_ker_eq_rad hφ).mpr hker),
    e, fun s => (he _).trans (hgen s)⟩

end W1Inf

end W1Infinity
