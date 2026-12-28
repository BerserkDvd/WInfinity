module

public import W1Infinity.Integral.Normalized
public import W1Infinity.VertexAlgebra.Transfer
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The integral form of `W_{1+∞}` over `ℚ[ε₁, ε₂, ψ]`

Let `Par = ℚ[ε₁, ε₂, ψ]` and let `ParLoc` be its localization at `ε₁ε₂`. Over `ParLoc` the algebra
`UniversalW1InfAt (ε₃/ε₁) (-ε₁ε₂ψ)` has a basis `b_m` of ordered words in the derivatives of `u_s = ε₁^(s-1) ε₂⁻¹ U_s`.
The `Par`-span of this basis is closed under all products (`exists_lattice_prod`). So the free module `WMonomial →₀ Par`
carries a vertex algebra structure over `Par` (`latticeVertexAlgebra`). Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3,
§4.6, have such a form for every matrix rank. They rescale by `ε₁^(s-1)` alone, and `-ε₂ψ` takes the place of `ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The parameter rings -/

/-- The universal parameter ring `ℚ[ε₁, ε₂, ψ]`. -/
abbrev Par : Type := MvPolynomial (Fin 3) ℚ

namespace Par

/-- The parameter `ε₁`. -/
def e₁ : Par := MvPolynomial.X 0
/-- The parameter `ε₂`. -/
def e₂ : Par := MvPolynomial.X 1
/-- The parameter `ψ`, the level of the current `J`. -/
def ψ : Par := MvPolynomial.X 2

theorem e₁_ne_zero : e₁ ≠ 0 := MvPolynomial.X_ne_zero 0
theorem e₂_ne_zero : e₂ ≠ 0 := MvPolynomial.X_ne_zero 1

theorem e₁_prime : Prime e₁ := MvPolynomial.prime_X
theorem e₂_prime : Prime e₂ := MvPolynomial.prime_X

theorem not_e₁_dvd_e₂ : ¬ e₁ ∣ e₂ := by
  unfold e₁ e₂
  rw [MvPolynomial.X_dvd_X]
  decide

end Par

open Par

/-- The localization of `Par` at `ε₁ε₂`. -/
abbrev ParLoc : Type := Localization.Away (e₁ * e₂)

theorem parLoc_le : Submonoid.powers (e₁ * e₂) ≤ nonZeroDivisors Par :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero e₁_ne_zero e₂_ne_zero)

instance : IsDomain ParLoc := IsLocalization.isDomain_localization parLoc_le

theorem parLoc_injective : Function.Injective (algebraMap Par ParLoc) :=
  IsLocalization.injective ParLoc parLoc_le

theorem isUnit_e₁e₂ : IsUnit (algebraMap Par ParLoc (e₁ * e₂)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_pair : IsUnit (algebraMap Par ParLoc e₁ * algebraMap Par ParLoc e₂) := by
  rw [← map_mul]; exact isUnit_e₁e₂

/-- `ε₁` as a unit of `ParLoc`. -/
def E₁ : ParLocˣ := (isUnit_of_mul_isUnit_left isUnit_pair).unit

/-- `ε₂` as a unit of `ParLoc`. -/
def E₂ : ParLocˣ := (isUnit_of_mul_isUnit_right isUnit_pair).unit

@[simp] theorem coe_E₁ : (E₁ : ParLoc) = algebraMap Par ParLoc e₁ := IsUnit.unit_spec _
@[simp] theorem coe_E₂ : (E₂ : ParLoc) = algebraMap Par ParLoc e₂ := IsUnit.unit_spec _

/-- `ψ` in `ParLoc`. -/
def Ψ : ParLoc := algebraMap Par ParLoc ψ

/-- The image of `Par` in `ParLoc`. -/
def intRange : Subalgebra ℚ ParLoc := (IsScalarTower.toAlgHom ℚ Par ParLoc).range

theorem mem_intRange {x : ParLoc} : x ∈ intRange ↔ ∃ f : Par, algebraMap Par ParLoc f = x :=
  Iff.rfl

/-- An element whose denominators can be cleared by a power of `ε₁`, and also by a power of `ε₂`,
is a polynomial. -/
theorem mem_intRange_of_pow {x : ParLoc} {M N : ℕ} (h₁ : (E₁ : ParLoc) ^ M * x ∈ intRange)
    (h₂ : (E₂ : ParLoc) ^ N * x ∈ intRange) : x ∈ intRange := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  change algebraMap Par ParLoc f = _ at hf
  change algebraMap Par ParLoc g = _ at hg
  rw [coe_E₁, ← map_pow] at hf
  rw [coe_E₂, ← map_pow] at hg
  have h : f * e₂ ^ N = g * e₁ ^ M := by
    apply parLoc_injective
    rw [map_mul, map_mul, hf, hg]; ring
  have hdvd : e₁ ^ M ∣ f := by
    refine e₁_prime.pow_dvd_of_dvd_mul_right M (b := e₂ ^ N) ?_ ⟨g, by rw [h, mul_comm]⟩
    exact fun h' => not_e₁_dvd_e₂ (e₁_prime.dvd_of_dvd_pow h')
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  change algebraMap Par ParLoc k = x
  have hne : algebraMap Par ParLoc (e₁ ^ M) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ parLoc_injective]
    exact pow_ne_zero _ e₁_ne_zero
  apply mul_left_cancel₀ hne
  rw [← map_mul, ← hk, hf]

/-- `λ = -ε₁ε₂ψ` in `ParLoc`. -/
def Λ : ParLoc := lamOf (E₁ : ParLoc) E₂ Ψ

theorem Λ_symm : lamOf (E₂ : ParLoc) E₁ Ψ = Λ := by unfold Λ lamOf; ring

/-- The normalized constants of singular products of generators are polynomials. -/
theorem normConst_mem {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) :
    normConst E₁ E₂ Λ n (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m ∈ intRange := by
  have h1 : (E₁ : ParLoc) ∈ intRange := mem_intRange.mpr ⟨e₁, coe_E₁.symm⟩
  have h2 : (E₂ : ParLoc) ∈ intRange := mem_intRange.mpr ⟨e₂, coe_E₂.symm⟩
  have h3 : Ψ ∈ intRange := ⟨ψ, rfl⟩
  obtain ⟨M, hM⟩ := exists_pow_mul_normConst_mem intRange h1 h2 h3 hn s t m
  obtain ⟨N, hN⟩ := exists_pow_mul_normConst_mem intRange h2 h1 h3 hn s t m
  rw [Λ_symm, ← normConst_symm] at hN
  exact mem_intRange_of_pow hM hN

/-! ### The lattice -/

/-- `W_{1+∞}` over `ParLoc`, in the parameters `(α, λ) = (ε₃/ε₁, -ε₁ε₂ψ)`. -/
abbrev LocW : Type := UniversalW1InfAt ParLoc (alphaOf E₁ E₂) Λ

/-- `LocW` as a module over `Par`. -/
instance : Module Par LocW := Module.compHom LocW (algebraMap Par ParLoc)

instance : IsScalarTower Par ParLoc LocW := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- `LocW` as a vertex algebra over `Par`. -/
@[instance_reducible]
def locVertexPar : VertexAlgebra Par LocW := restrictScalars Par ParLoc LocW

/-- The rescaled generator `u_{s+1} = ε₁^s ε₂⁻¹ U_{s+1}`. -/
def locGen (s : ℕ) : LocW := (genUnit E₁ E₂ s : ParLoc) • UniversalW1InfAt.W_gen s

/-- The rescaled basis vector. -/
def locBasis (m : WMonomial) : LocW := (monUnit E₁ E₂ m : ParLoc) • UniversalW1InfAt.basisVec m

theorem basisVec_eq_derivWord {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) (m : WMonomial) :
    (UniversalW1InfAt.basisVec m : UniversalW1InfAt R α lam) =
      derivWord R UniversalW1InfAt.W_gen (wMonList m) := UniversalW1InfAt.basisVec_eq_foldr m

theorem locBasis_eq (m : WMonomial) : locBasis m = derivWord ParLoc locGen (wMonList m) := by
  have h := derivWord_smul (R := ParLoc) (fun s => (genUnit E₁ E₂ s : ParLoc))
    (UniversalW1InfAt.W_gen : ℕ → LocW) (wMonList m)
  unfold locBasis locGen
  rw [h, basisVec_eq_derivWord, coe_monUnit]
  exact congrArg (· • _) (monScale_eq_list (fun s => (genUnit E₁ E₂ s : ParLoc)) m).symm

theorem derivWord_par (g : ℕ → LocW) (l : List (ℕ × ℕ)) :
    letI := locVertexPar
    derivWord Par g l = derivWord ParLoc g l :=
  letI := locVertexPar
  (scalarMap_isVertexHom Par ParLoc LocW).map_derivWord g l

/-- The product of two rescaled basis vectors, with normalized constants. -/
theorem prod_locBasis (n : ℤ) (m₁ m₂ : WMonomial) :
    prod (𝕜 := ParLoc) n (locBasis m₁) (locBasis m₂) =
      if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
        ∑ m : WMonomialOfWeight (prodWeight n m₁ m₂),
          normConst E₁ E₂ Λ n m₁ m₂ m.1 • locBasis m.1
      else 0 := by
  unfold locBasis
  simp only [map_smul, LinearMap.smul_apply]
  rw [UniversalW1InfAt.prod_eq, UniversalW1InfAt.prod_basisVec]
  unfold UniversalW1InfAt.prodOnBasis
  split
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, smul_smul, smul_smul, normConst_mul]; congr 1; ring
  · rw [smul_zero, smul_zero]

/-- The degree of the monomial, counted without derivatives, is at most its weight. -/
theorem listDeg_wMonList (m : WMonomial) :
    listDeg (fun s => s + 1) (wMonList m) ≤ wMonWeight m := by
  unfold listDeg
  rw [sum_map_wMonList m fun p => p.1 + 1]
  unfold wMonWeight Finsupp.sum
  exact Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (by omega)

theorem locGen_eq_locBasis (s : ℕ) : locGen s = locBasis (Finsupp.single (s, 0) 1) := by
  unfold locGen locBasis
  rw [monUnit_single]; rfl

/-- The rescaled generators satisfy the pole bound over `Par`. -/
theorem locGen_poleBound :
    letI := locVertexPar
    PoleBound Par locGen (fun s => s + 1) := by
  let _ := locVertexPar
  refine ⟨fun s => Nat.succ_pos s, fun s t n => ?_⟩
  change prod (𝕜 := ParLoc) (n : ℤ) (locGen s) (locGen t) ∈ _
  rw [locGen_eq_locBasis, locGen_eq_locBasis, prod_locBasis]
  split
  · rename_i hlt
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨f, hf⟩ := normConst_mem (Int.natCast_nonneg n) s t m.1
    change algebraMap Par ParLoc f = _ at hf
    rw [← hf, algebraMap_smul, locBasis_eq, ← derivWord_par]
    refine Submodule.smul_mem _ _ (derivWord_mem ?_)
    refine (listDeg_wMonList m.1).trans ?_
    rw [m.2]
    unfold prodWeight
    rw [wMonWeight_single, wMonWeight_single]
    omega
  · exact zero_mem _

/-- The number of times a letter occurs in the ordered list of a monomial. -/
theorem count_wMonList (m : WMonomial) (p : ℕ × ℕ) : (wMonList m).count p = m p := by
  have h := sum_map_wMonList m fun q => if q = p then 1 else 0
  have h1 : ((wMonList m).map fun q => if q = p then 1 else 0).sum = (wMonList m).count p := by
    induction wMonList m with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases hq : q = p <;> simp [hq, add_comm]
  rw [← h1, h, Finsupp.sum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hp; exact (Finsupp.notMem_support_iff.mp hp).symm

/-- The monomial of a list of letters. -/
def monOfList (l : List (ℕ × ℕ)) : WMonomial := Multiset.toFinsupp (l : Multiset (ℕ × ℕ))

theorem wMonList_monOfList (l : List (ℕ × ℕ)) : (wMonList (monOfList l)).Perm l := by
  rw [List.perm_iff_count]
  intro p
  rw [count_wMonList, monOfList, Multiset.toFinsupp_apply, Multiset.coe_count]

/-- The coordinates of the lattice. -/
def latticeMap : (WMonomial →₀ Par) →ₛₗ[algebraMap Par ParLoc] LocW where
  toFun x := x.sum fun m c => algebraMap Par ParLoc c • locBasis m
  map_add' x y := Finsupp.sum_add_index' (fun m => by rw [map_zero, zero_smul])
    (fun m a b => by rw [map_add, add_smul])
  map_smul' c x := by
    rw [Finsupp.sum_smul_index' (fun m => by rw [map_zero, zero_smul]), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun m _ => by rw [smul_eq_mul, map_mul, mul_smul]

@[simp] theorem latticeMap_single (m : WMonomial) (c : Par) :
    latticeMap (Finsupp.single m c) = algebraMap Par ParLoc c • locBasis m :=
  Finsupp.sum_single_index (h := fun m c => algebraMap Par ParLoc c • locBasis m)
    (by rw [map_zero, zero_smul])

theorem latticeMap_coeff (x : WMonomial →₀ Par) (m : WMonomial) :
    (latticeMap x).toFinsupp m = algebraMap Par ParLoc (x m) * (monUnit E₁ E₂ m : ParLoc) := by
  change (UniversalW1InfAt.toFinsuppEquiv
    (x.sum fun m c => algebraMap Par ParLoc c • locBasis m)) m = _
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · unfold locBasis
    rw [map_smul, map_smul]
    change algebraMap Par ParLoc (x m) •
      ((monUnit E₁ E₂ m : ParLoc) • (Finsupp.single m (1 : ParLoc)) m) = _
    rw [Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
  · intro m' _ hm'
    unfold locBasis
    rw [map_smul, map_smul]
    change algebraMap Par ParLoc (x m') •
      ((monUnit E₁ E₂ m' : ParLoc) • (Finsupp.single m' (1 : ParLoc)) m) = _
    rw [Finsupp.single_eq_of_ne (Ne.symm hm'), smul_zero, smul_zero]
  · intro hm
    rw [Finsupp.notMem_support_iff.mp hm, map_zero, zero_smul, map_zero]; rfl

theorem latticeMap_injective : Function.Injective latticeMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext1 m
  have h1 := latticeMap_coeff x m
  rw [hx] at h1
  have h2 : algebraMap Par ParLoc (x m) * (monUnit E₁ E₂ m : ParLoc) = 0 := h1.symm
  rw [Units.mul_left_eq_zero] at h2
  exact (map_eq_zero_iff _ parLoc_injective).mp h2

theorem mem_range_latticeMap_of_allWords {x : LocW}
    (hx : letI := locVertexPar; x ∈ allWords Par locGen) : ∃ z, latticeMap z = x := by
  let _ := locVertexPar
  obtain ⟨d, hd⟩ := exists_wordSpan (fun s => s + 1) hx
  have h := locGen_poleBound.wordSpan_le_sorted (fun l => wMonList (monOfList l))
    wMonList_monOfList d hd
  clear hx hd
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, _, rfl⟩ := hy
    refine ⟨Finsupp.single (monOfList l)
      (algebraMap ℚ Par ((wordFactorial (wMonList (monOfList l)) : ℚ)⁻¹)), ?_⟩
    rw [latticeMap_single, modeWord_eq, derivWord_par, ← locBasis_eq, algebraMap_smul]
  | zero => exact ⟨0, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | smul c y _ hy =>
    obtain ⟨a, ha⟩ := hy
    exact ⟨c • a, by rw [map_smulₛₗ, ha, algebraMap_smul]⟩

theorem latticeMap_mem_allWords (x : WMonomial →₀ Par) :
    letI := locVertexPar
    latticeMap x ∈ allWords Par locGen := by
  let _ := locVertexPar
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single m c =>
    rw [latticeMap_single, algebraMap_smul, locBasis_eq, ← derivWord_par, derivWord_eq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- **Integrality.** The lattice is closed under all products. -/
theorem exists_lattice_prod (n : ℤ) (x y : WMonomial →₀ Par) :
    ∃ z, latticeMap z = prod (𝕜 := ParLoc) n (latticeMap x) (latticeMap y) :=
  letI := locVertexPar
  mem_range_latticeMap_of_allWords
    (locGen_poleBound.allWords_prod_mem (latticeMap_mem_allWords x) (latticeMap_mem_allWords y) n)

/-- The products of the lattice, as a function. -/
def latticeOp (n : ℤ) (x y : WMonomial →₀ Par) : WMonomial →₀ Par :=
  Classical.choose (exists_lattice_prod n x y)

theorem latticeMap_op (n : ℤ) (x y : WMonomial →₀ Par) :
    latticeMap (latticeOp n x y) = prod (𝕜 := ParLoc) n (latticeMap x) (latticeMap y) :=
  Classical.choose_spec (exists_lattice_prod n x y)

/-- The products of the lattice. -/
def latticeProd (n : ℤ) :
    (WMonomial →₀ Par) →ₗ[Par] (WMonomial →₀ Par) →ₗ[Par] (WMonomial →₀ Par) :=
  LinearMap.mk₂ Par (latticeOp n)
    (fun x y z => latticeMap_injective (by
      rw [map_add, latticeMap_op, latticeMap_op, latticeMap_op, map_add, map_add,
        LinearMap.add_apply]))
    (fun c x y => latticeMap_injective (by
      rw [map_smulₛₗ, latticeMap_op, latticeMap_op, map_smulₛₗ, map_smul, LinearMap.smul_apply]))
    (fun x y z => latticeMap_injective (by
      rw [map_add, latticeMap_op, latticeMap_op, latticeMap_op, map_add, map_add]))
    (fun c x y => latticeMap_injective (by
      rw [map_smulₛₗ, latticeMap_op, latticeMap_op, map_smulₛₗ, map_smul]))

theorem latticeMap_prod (n : ℤ) (x y : WMonomial →₀ Par) :
    latticeMap (latticeProd n x y) = prod (𝕜 := ParLoc) n (latticeMap x) (latticeMap y) :=
  latticeMap_op n x y

theorem latticeMap_vac : latticeMap (Finsupp.single 0 1) = vac (𝕜 := ParLoc) := by
  rw [latticeMap_single, map_one, one_smul]
  unfold locBasis
  rw [monUnit_zero, Units.val_one, one_smul]; rfl

/-- The vertex algebra structure on the lattice. -/
@[instance_reducible]
def latticeVertexAlgebra : VertexAlgebra Par (WMonomial →₀ Par) :=
  ofInjective latticeMap latticeMap_injective (Finsupp.single 0 1) latticeProd latticeMap_vac
    latticeMap_prod

theorem latticeMap_isVertexHom :
    letI := latticeVertexAlgebra
    IsVertexHom latticeMap :=
  letI := latticeVertexAlgebra
  ⟨latticeMap_vac, latticeMap_prod⟩

/-! ### Weights -/

/-- The products preserve conformal weight. -/
theorem latticeProd_weight {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (h : latticeProd n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) m₃ ≠ 0) :
    (wMonWeight m₃ : ℤ) = wMonWeight m₁ + wMonWeight m₂ - n - 1 := by
  have h1 := latticeMap_coeff (latticeProd n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1)) m₃
  rw [latticeMap_prod, latticeMap_single, latticeMap_single, map_one, one_smul, one_smul] at h1
  have h2 : (prod (𝕜 := ParLoc) n (locBasis m₁) (locBasis m₂)).toFinsupp m₃ ≠ 0 := by
    rw [h1]
    exact mul_ne_zero (by rwa [Ne, map_eq_zero_iff _ parLoc_injective]) (Units.ne_zero _)
  unfold locBasis at h2
  simp only [map_smul, LinearMap.smul_apply] at h2
  rw [UniversalW1InfAt.prod_eq, UniversalW1InfAt.prod_basisVec] at h2
  have h3 : m₃ ∈ (UniversalW1InfAt.prodOnBasis (R := ParLoc) (α := alphaOf E₁ E₂) (lam := Λ)
      n m₁ m₂).toFinsupp.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply h2
    rw [UniversalW1InfAt.smul_toFinsupp, UniversalW1InfAt.smul_toFinsupp, Finsupp.smul_apply,
      Finsupp.smul_apply, h0, smul_zero, smul_zero]
  obtain ⟨h4, h5⟩ := UniversalW1InfAt.prodOnBasis_support_weight h3
  rw [h5]
  unfold prodWeight
  omega

end W1Infinity
