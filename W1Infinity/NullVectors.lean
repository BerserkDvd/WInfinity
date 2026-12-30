module

public import W1Infinity.FockForm
public import VertexAlgebraTools.Algebra.Determinants
public import VertexAlgebraTools.Constructions.GeneratedSubalgebras
public import VertexAlgebraTools.SimpleQuotients.Quotients

import Mathlib.Algebra.CharP.Algebra
import VertexAlgebraTools.Algebra.Eigenvectors
import VertexAlgebraTools.SimpleQuotients.Simplicity
import W1Infinity.WeightGrading

/-!
# Null vectors of `W_{1+∞}`

A vector `x` lies in the radical of the vacuum functional when `⟨0|b₍ₙ₎x⟩ = 0` for every `b` and `n`.
For each weight `d` there is a nonzero polynomial `discriminant d` in the parameters `ε₁, ε₂, ψ`.
If multiplication by its specialized value is injective on the base ring, the radical in weight `d`
vanishes (`eq_zero_of_mem_rad_of_mem_wt`). In a domain a nonzero value suffices. In a ring with
zero divisors it need not suffice.

Over a domain, algebraic independence of the parameters gives a zero radical
(`eq_zero_of_mem_rad_of_injective`). Over a field the radical is the largest proper ideal
(`IsIdeal.le_rad`), so simplicity is equivalent to vanishing of the radical (`isSimple_iff`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

/-! ### Discriminants -/

section Discriminant

universe u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

variable (R ε₁ ε₂ ψ) in
/-- The matrix elements `⟨0| (basis m)₍ₙ₎ (basis m') ⟩`, for `w = (m, n)`. -/
def pairing (w : WMonomial × ℤ) (m' : WMonomial) : R :=
  vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) w.2 (basis w.1) (basis m'))

theorem paramHom_pairing (w : WMonomial × ℤ) (m' : WMonomial) :
    paramHom ε₁ ε₂ ψ (pairing Par Par.e₁ Par.e₂ Par.ψ w m') = pairing R ε₁ ε₂ ψ w m' := by
  have h := (ofUniv_isVertexHom ε₁ ε₂ ψ).map_prod w.2 (basis w.1) (basis m')
  rw [map_basis, map_basis] at h
  exact congrArg (fun x => x.coeff 0) h

/-- The monomials of weight `d`. -/
abbrev WtIndex (d : ℕ) : Type := {m : WMonomial // wMonWeight m = d}

instance (d : ℕ) : Fintype (WtIndex d) := Fintype.ofFinite _

theorem eq_sum_wtIndex {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    x = ∑ j : WtIndex d, x.coeff j.1 • basis j.1 := by
  classical
  conv_lhs => rw [eq_sum_basis x]
  have h1 : ∑ j : WtIndex d, x.coeff j.1 • (basis j.1 : W1Inf R ε₁ ε₂ ψ) =
      ∑ m ∈ Finset.univ.image fun j : WtIndex d => j.1, x.coeff m • basis m := by
    rw [Finset.sum_image fun a _ b _ h => Subtype.ext h]
  rw [h1]
  refine Finset.sum_subset (fun m hm => ?_) fun m _ hm => ?_
  · have h2 : wMonWeight m = d := by exact_mod_cast hx m (Finsupp.mem_support_iff.mp hm)
    exact Finset.mem_image.mpr ⟨⟨m, h2⟩, Finset.mem_univ _, rfl⟩
  · rw [Finsupp.notMem_support_iff.mp hm, zero_smul]

/-- Null vectors of weight `d` in coordinates. -/
theorem sum_pairing_eq_zero {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d)
    (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) (w : WMonomial × ℤ) :
    ∑ j : WtIndex d, pairing R ε₁ ε₂ ψ w j.1 * x.coeff j.1 = 0 := by
  have h1 := h (basis w.1) w.2
  rw [eq_sum_wtIndex hx, map_sum, map_sum] at h1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem mem_rad_of_pairing {x : W1Inf R ε₁ ε₂ ψ}
    (h : ∀ w : WMonomial × ℤ, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) w.2 (basis w.1) x) = 0) :
    x ∈ rad (vacCoeff R ε₁ ε₂ ψ) := fun b n => by
  rw [eq_sum_basis b, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, h (m, n), smul_zero]

/-- The matrix elements at `(1, -1, d)` separate vectors of weight `d`. -/
theorem special_separates (d : ℕ) (c : WtIndex d → ℚ)
    (h : ∀ w, ∑ j, pairing ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) w j.1 * c j = 0) : c = 0 := by
  classical
  let x : W1Inf ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) := ∑ j : WtIndex d, c j • basis j.1
  have hx : x ∈ wt ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) d :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (by
      have h1 := basis_mem_wt (R := ℚ) (ε₁ := ((1 : ℚˣ) : ℚ)) (ε₂ := ((-1 : ℚˣ) : ℚ))
        (ψ := d * level₃ 1 (-1)) j.1
      rwa [j.2] at h1)
  have h0 : x = 0 := eq_zero_of_mem_rad_special d (fun m hm => by
      have h1 := hx m hm
      omega) (mem_rad_of_pairing fun w => by
    refine Eq.trans ?_ (h w)
    change vacCoeff ℚ _ _ _ (prod (𝕜 := ℚ) w.2 (basis w.1) (∑ j : WtIndex d, c j • basis j.1)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl)
  have hli := (basis (R := ℚ) (ε₁ := ((1 : ℚˣ) : ℚ)) (ε₂ := ((-1 : ℚˣ) : ℚ))
    (ψ := d * level₃ 1 (-1))).linearIndependent.comp (fun j : WtIndex d => j.1) Subtype.val_injective
  exact funext fun j => Fintype.linearIndependent_iff.mp hli c h0 j

open Classical in
/-- The rows of the discriminant in weight `d`. -/
def discRow (d : ℕ) : WtIndex d → WMonomial × ℤ :=
  Classical.choose (VertexAlgebraTools.exists_det_ne_zero (fun w (j : WtIndex d) =>
    pairing ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) w j.1) (special_separates d))

open Classical in
/-- **The discriminant in weight `d`**: a determinant of matrix elements between vectors of weight `d`, as a
polynomial in the parameters. -/
def discriminant (d : ℕ) : Par :=
  (Matrix.of fun i j : WtIndex d => pairing Par Par.e₁ Par.e₂ Par.ψ (discRow d i) j.1).det

open Classical in
theorem paramHom_discriminant (d : ℕ) : paramHom ε₁ ε₂ ψ (discriminant d) =
    (Matrix.of fun i j : WtIndex d => pairing R ε₁ ε₂ ψ (discRow d i) j.1).det := by
  unfold discriminant
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact paramHom_pairing _ _

/-- The discriminant in weight `d` is not the zero polynomial. -/
theorem discriminant_ne_zero (d : ℕ) : discriminant d ≠ 0 := fun h => by
  classical
  have h1 := paramHom_discriminant (ε₁ := ((1 : ℚˣ) : ℚ)) (ε₂ := ((-1 : ℚˣ) : ℚ)) (ψ := d * level₃ 1 (-1)) d
  rw [h, map_zero] at h1
  exact Classical.choose_spec (VertexAlgebraTools.exists_det_ne_zero (fun w (j : WtIndex d) =>
    pairing ℚ ((1 : ℚˣ) : ℚ) ((-1 : ℚˣ) : ℚ) (d * level₃ 1 (-1)) w j.1) (special_separates d)) h1.symm

/-- **No null vectors of weight `d`** at parameters where the discriminant is not a zero divisor. -/
theorem eq_zero_of_mem_rad_of_mem_wt {d : ℕ}
    (hd : ∀ r : R, paramHom ε₁ ε₂ ψ (discriminant d) * r = 0 → r = 0) {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : x = 0 := by
  classical
  let M : Matrix (WtIndex d) (WtIndex d) R := Matrix.of fun i j => pairing R ε₁ ε₂ ψ (discRow d i) j.1
  have h1 : M.mulVec (fun j => x.coeff j.1) = 0 := funext fun i => sum_pairing_eq_zero hx h (discRow d i)
  have h2 : M.det • (fun j : WtIndex d => x.coeff j.1) = 0 := by
    have h3 : M.adjugate.mulVec (M.mulVec fun j => x.coeff j.1) = M.det • fun j => x.coeff j.1 := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← h3, h1, Matrix.mulVec_zero]
  rw [eq_sum_wtIndex hx]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h4 : x.coeff j.1 = 0 := hd _ (by
    rw [paramHom_discriminant]
    exact congrFun h2 j)
  rw [h4, zero_smul]

/-- The homogeneous components of a null vector are null vectors. -/
theorem wtProj_mem_rad {x : W1Inf R ε₁ ε₂ ψ} (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) (d : ℤ) :
    wtProj d x ∈ rad (vacCoeff R ε₁ ε₂ ψ) := fun b n => by
  classical
  induction b using homogeneous_induction with
  | h0 => rw [map_zero, LinearMap.zero_apply, map_zero]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_zero]
  | hhom e b hb =>
    by_cases hd : (e : ℤ) + d - n - 1 = 0
    · obtain ⟨S, h1, h2⟩ := wt_decomp x
      have h3 := h b n
      rw [h2, map_sum, map_sum] at h3
      have h4 : ∀ d' ∈ S, d' ≠ d → vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) n b (wtProj d' x)) = 0 :=
        fun d' _ hd' => vacCoeff_of_wt (d := e + d' - n - 1) (by omega) (prod_mem_wt hb (wtProj_mem _ _) n)
      rwa [Finset.sum_eq_single d h4 fun hS => by rw [h1 d hS, map_zero, map_zero]] at h3
    · exact vacCoeff_of_wt hd (prod_mem_wt hb (wtProj_mem _ _) n)

/-- **`W_{1+∞}` has no null vectors** at parameters where no discriminant is a zero divisor. -/
theorem eq_zero_of_mem_rad (hd : ∀ (d : ℕ) (r : R), paramHom ε₁ ε₂ ψ (discriminant d) * r = 0 → r = 0)
    {x : W1Inf R ε₁ ε₂ ψ} (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : x = 0 := by
  obtain ⟨S, -, h2⟩ := wt_decomp x
  rw [h2]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd0 : 0 ≤ d
  · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    exact eq_zero_of_mem_rad_of_mem_wt (hd e) (wtProj_mem _ _) (wtProj_mem_rad h _)
  · exact eq_zero_of_wt_neg (by omega) (wtProj_mem d x)

/-- Over a domain, algebraic independence of the parameters rules out nonzero null vectors. -/
theorem eq_zero_of_mem_rad_of_injective [IsDomain R] (hinj : Function.Injective (paramHom ε₁ ε₂ ψ))
    {x : W1Inf R ε₁ ε₂ ψ} (h : x ∈ rad (vacCoeff R ε₁ ε₂ ψ)) : x = 0 :=
  eq_zero_of_mem_rad (fun d _ hr => (mul_eq_zero.mp hr).resolve_left fun h0 =>
    discriminant_ne_zero d (hinj (h0.trans (map_zero _).symm))) h

/-- The universal algebra over `ℚ[ε₁, ε₂, ψ]` has no null vectors. -/
theorem univ_eq_zero_of_mem_rad {x : Univ} (h : x ∈ rad (vacCoeff Par Par.e₁ Par.e₂ Par.ψ)) : x = 0 :=
  eq_zero_of_mem_rad_of_injective (by rw [paramHom_univ]; exact fun _ _ h => h) h

end Discriminant

/-! ### Ideals -/

section Ideal

/-- A subspace that is stable under all modes. Because `T` is the zero mode of the stress tensor, it is a two-sided
ideal (`IsIdeal.prod_right`). -/
def IsIdeal {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} (I : Submodule R (W1Inf R ε₁ ε₂ ψ)) : Prop :=
  ∀ (a : W1Inf R ε₁ ε₂ ψ) (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ), x ∈ I → prod (𝕜 := R) n a x ∈ I

theorem IsIdeal.prod_right {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}
    {I : Submodule R (W1Inf R ε₁ ε₂ ψ)} (hI : IsIdeal I) {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ I)
    (a : W1Inf R ε₁ ε₂ ψ) (n : ℤ) : prod (𝕜 := R) n x a ∈ I := by
  rw [skew_formula]
  have key : ∀ (k : ℕ) (y : W1Inf R ε₁ ε₂ ψ), y ∈ I → ((T (𝕜 := R))^[k]) y ∈ I := fun k y hy => by
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← stress_zero ε₁ ε₂ ψ]
      exact hI _ _ _ ih
  exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (key _ _ (hI _ _ _ hx))

theorem rad_isIdeal {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) :
    IsIdeal (rad (vacCoeff R ε₁ ε₂ ψ)) := fun a n _ hx => prod_mem_rad_left hx a n

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- `L₀ = T₍₁₎` multiplies the vectors of weight `d` by `d`. -/
theorem stress_one_int {d : ℤ} {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ d) :
    prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) x = (d : K) • x := (weightGrading_isCompatible K ε₁ ε₂ ψ).mode_zero hx

/-- If a subspace is stable under `L₀`, it contains the component of weight zero of each of its elements. -/
theorem wtProj_zero_mem {I : Submodule K (W1Inf K ε₁ ε₂ ψ)}
    (hI : ∀ x ∈ I, prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) x ∈ I) {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ I) :
    wtProj 0 x ∈ I := by
  have _ : CharZero K := algebraRat.charZero K
  -- the subspace is the sum of its homogeneous components
  have h1 : I ≤ ⨆ d, I ⊓ wt K ε₁ ε₂ ψ d := VertexAlgebraTools.le_iSup_inf
    (D := fun _ : Unit => prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ)) (μ := fun (d : ℤ) _ => (d : K))
    (fun _ _ h => Int.cast_injective (congrFun h ())) (fun _ _ hy _ => stress_one_int hy)
    (isInternal_wt K ε₁ ε₂ ψ).submodule_iSup_eq_top fun _ => hI
  have h2 : (⨆ d, I ⊓ wt K ε₁ ε₂ ψ d) ≤ I.comap (wtProj 0) := iSup_le fun d y hy => by
    by_cases hd : 0 = d
    · rw [Submodule.mem_comap, hd, wtProj_of_mem hy.2]
      exact hy.1
    · rw [Submodule.mem_comap, wtProj_of_mem_ne hd hy.2]
      exact zero_mem _
  exact h2 (h1 hx)

/-- The vacuum functional vanishes on subspaces that are stable under `L₀` and do not contain the vacuum. -/
theorem vacCoeff_eq_zero_of_mem {I : Submodule K (W1Inf K ε₁ ε₂ ψ)}
    (hI : ∀ x ∈ I, prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) x ∈ I) (hvac : vac (𝕜 := K) ∉ I)
    {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ I) : vacCoeff K ε₁ ε₂ ψ x = 0 := by
  have h1 := wtProj_zero_mem hI hx
  rw [eq_smul_vac (wtProj_mem 0 _)] at h1
  have h2 : vacCoeff K ε₁ ε₂ ψ (wtProj 0 x) = vacCoeff K ε₁ ε₂ ψ x := by
    rw [vacCoeff_apply, wtProj_coeff, wMonWeight_zero, Nat.cast_zero, ite_eq_left rfl]; rfl
  rw [h2] at h1
  by_contra h
  have h3 := Submodule.smul_mem I (vacCoeff K ε₁ ε₂ ψ x)⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ h, one_smul] at h3
  exact hvac h3

/-- **The null vectors form the largest proper ideal.** -/
theorem IsIdeal.le_rad {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} (hI : IsIdeal I) (hvac : vac (𝕜 := K) ∉ I) :
    I ≤ rad (vacCoeff K ε₁ ε₂ ψ) := fun x hx b n =>
  vacCoeff_eq_zero_of_mem (fun _ hy => hI _ _ _ hy) hvac (hI b n x hx)

theorem IsIdeal.eq_top {I : Submodule K (W1Inf K ε₁ ε₂ ψ)} (hI : IsIdeal I) (hvac : vac (𝕜 := K) ∈ I) :
    I = ⊤ := eq_top_iff.mpr fun x _ => by
  have h := hI x (-1) _ hvac
  rwa [prod_vac_neg_one] at h

theorem vac_notMem_rad : vac (𝕜 := K) ∉ rad (vacCoeff K ε₁ ε₂ ψ) := fun h => by
  have h1 := apply_eq_zero_of_mem_rad h
  rw [vacCoeff_vac] at h1
  exact one_ne_zero h1

variable (K ε₁ ε₂ ψ) in
/-- The algebra is simple: there are no ideals except zero and everything. For `W_{1+∞}` this is the property
`IsSimpleVertexAlgebra` of a vertex algebra. -/
def IsSimple : Prop := ∀ I : Submodule K (W1Inf K ε₁ ε₂ ψ), IsIdeal I → I = ⊥ ∨ I = ⊤

/-- **`W_{1+∞}` is simple if and only if it has no null vectors.** -/
theorem isSimple_iff : IsSimple K ε₁ ε₂ ψ ↔ ∀ x ∈ rad (vacCoeff K ε₁ ε₂ ψ), x = 0 := by
  constructor
  · intro h x hx
    rcases h _ (rad_isIdeal ε₁ ε₂ ψ) with h1 | h1
    · rwa [h1, Submodule.mem_bot] at hx
    · exact absurd (h1 ▸ Submodule.mem_top) (vac_notMem_rad (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ))
  · intro h I hI
    by_cases hvac : vac (𝕜 := K) ∈ I
    · exact Or.inr (hI.eq_top hvac)
    · exact Or.inl (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (h x (hI.le_rad hvac hx)))

/-- **`W_{1+∞}` is simple at parameters where no discriminant vanishes.** -/
theorem isSimple_of_discriminant (h : ∀ d, paramHom ε₁ ε₂ ψ (discriminant d) ≠ 0) : IsSimple K ε₁ ε₂ ψ :=
  isSimple_iff.mpr fun _ hx => eq_zero_of_mem_rad (fun d _ hr => (mul_eq_zero.mp hr).resolve_left (h d)) hx

/-- **`W_{1+∞}` is simple at algebraically independent parameters.** -/
theorem isSimple_of_injective (h : Function.Injective (paramHom ε₁ ε₂ ψ)) : IsSimple K ε₁ ε₂ ψ :=
  isSimple_iff.mpr fun _ hx => eq_zero_of_mem_rad_of_injective h hx

end Ideal

/-! ### The simple quotient -/

section Quotient

variable (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

/-- `W_{1+∞}` divided by its null vectors. Over a field this is a simple vertex algebra (`simpleQuotient_simple`),
and the only simple quotient, because the null vectors are the largest proper ideal. -/
abbrev SimpleQuotient : Type _ := NullQuotient (χ := vacCoeff R ε₁ ε₂ ψ) vacCoeff_T

/-- The projection from `W_{1+∞}` to its quotient by the null vectors. -/
abbrev toSimpleQuotient : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (SimpleQuotient R ε₁ ε₂ ψ) :=
  (nullIdeal (χ := vacCoeff R ε₁ ε₂ ψ) vacCoeff_T).quot

/-- **The quotient of `W_{1+∞}` by its null vectors is simple.** -/
theorem simpleQuotient_simple {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}
    (I : Submodule K (SimpleQuotient K ε₁ ε₂ ψ))
    (hI : ∀ (a : SimpleQuotient K ε₁ ε₂ ψ) (n : ℤ) (x : SimpleQuotient K ε₁ ε₂ ψ), x ∈ I →
      prod (𝕜 := K) n a x ∈ I) : I = ⊥ ∨ I = ⊤ :=
  VertexAlgebraTools.nullQuotient_simple (weightGrading_cftType K ε₁ ε₂ ψ) (fun _ hd _ hx => vacCoeff_of_wt hd hx)
    vacCoeff_T hI

end Quotient

/-! ### Exact reconstruction -/

section Reconstruction

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {W : Type v} [AddCommGroup W] [Module R W]
  [VertexAlgebra R W] {ω : W →ₗ[R] R}

/-- The fields `t s` *generate the simple quotient of `W_{1+∞}` up to null vectors*, for the functional `ω`: in the
subalgebra generated by the `t s` the functional vanishes on derivatives, and the quotient of this subalgebra by its
null vectors is isomorphic to the quotient of `W_{1+∞}` by its null vectors, with `tgen s ↦ t s`. -/
def GeneratesSimpleQuotient (ε₁ ε₂ ψ : R) (ω : W →ₗ[R] R) (t : ℕ → W) : Prop :=
  ∃ (hω : ∀ w, (ω.comp (VertexSubalgebra.generated R t).carrier.subtype) (T (𝕜 := R) w) = 0)
    (e : VertexAlgEquiv R (SimpleQuotient R ε₁ ε₂ ψ) (NullQuotient hω)),
    ∀ s, e (toSimpleQuotient R ε₁ ε₂ ψ (tgen ε₁ ε₂ ψ s)) = (nullIdeal hω).quot (VertexSubalgebra.generator t s)

end Reconstruction

end W1Inf

end W1Infinity
