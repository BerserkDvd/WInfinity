module

public import VertexAlgebraTools.ModeLocalization.Modules

import Mathlib.Tactic.NoncommRing

/-!
# Fractions in the localization, the Ore formula, and maps of localizations

Let `e` be an operator on a vector space `M`. The localization `M[e⁻¹]` (`Loc`) consists of the fractions `m/e^k`
(`locDiv`), and `T_e(M) = M[e⁻¹]/M` (`Tw`) of their classes (`twDiv`).

* `locDiv_eq_locDiv_iff`: **equality of fractions**: `m/e^k = m'/e^{k'}` if and only if
  `e^{l+k'} m = e^{l+k} m'` for some `l`.
* `locAct_locDiv`: **the Ore formula**: for `x ∈ adNil e` with `(ad e)^N x = 0`,
  `x (m/e^k) = ∑_{i<N} C(k+i-1, i) ((ad e)^i x)(m) / e^{k+i}`.
* `locMap`, `twMap`: a linear map `f : M → M'` with `f ∘ e = e' ∘ f` induces maps `M[e⁻¹] → M'[e'⁻¹]` and
  `T_e(M) → T_{e'}(M')`, `m/e^k ↦ f(m)/e'^k` (`locMap_locDiv`, `twMap_twDiv`).
* `twMap_act`: **functoriality for modules.** If `f` intertwines the modes of two modules through a homomorphism `φ`
  of vertex superalgebras, and `e = u₍P₎`, `e' = φ(u)₍P₎`, then `twMap f` intertwines the modes of the twists
  `T_e(M)` and `T_{e'}(M')`.

*Proof.* The operator `e` is invertible on `M[e⁻¹]` (`locInv`), and `m/e^k = e^{-k}(m/1)`. The power `e^k` applied to
`m/e^k` gives `m/1`, and `e^k` is injective on `M[e⁻¹]`; all identities between fractions are checked after applying
a power of `e`. Equality of fractions: if `m/e^k = m'/e^{k'}`, then `e^{k'} m/1 = e^k m'/1`, and the kernel of
`M → M[e⁻¹]` consists of the vectors annihilated by a power of `e`. The Ore formula is an identity of operators
`x e^{-k} = ∑_i C(k+i-1, i) e^{-k-i} (ad e)^i x` (`mul_inv_pow_eq_sum`): for `k = 1` it is
`x e^{-1} = e^{-1} x + e^{-1} ((ad e) x) e^{-1}`, iterated `N` times; the step from `k` to `k + 1` combines the two
sums along the diagonals with `∑_{i ≤ s} C(k+i-1, i) = C(k+s, s)` (`sum_range_choose_add_sub_one`). The map `locMap`
sends a chosen fraction `m/e^k` of a vector to `f(m)/e'^k`; it does not depend on the choice because `f` intertwines
the powers of `e` and `e'`, and it is linear because two fractions have the common denominator `e^{k+k'}`. The modes of
both twists are given on the fractions by the Ore formula, with the same coefficients (`locMap_locAct`).

*Source.* The Ore formula is in Futorny and Křižka, *Positive energy representations of affine vertex algebras*,
arXiv:2002.05586v1, in the proof of Proposition 4.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra
open OreLocalization

/-! ### The Ore formula for an invertible operator -/

section Inverse

/-- **The hockey-stick identity** `∑_{i ≤ s} C(k+i-1, i) = C(k+s, s)` (with `C(i-1, i) = 0` for `k = 0`, `i ≥ 1`). -/
theorem sum_range_choose_add_sub_one (k s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), (k + i - 1).choose i = (k + s).choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show k + (s + 1) - 1 = k + s by omega, ← Nat.choose_succ_succ', ← add_assoc]

variable {R X : Type*} [Field R] [AddCommGroup X] [Module R X] {ε εinv : Module.End R X}

/-- **Moving an inverse to the left**: if `ε` and `εinv` are inverse to each other and `(ad ε)^N y = 0`, then
`y εinv = ∑_{i<N} εinv^{i+1} (ad ε)^i y`. -/
theorem mul_inv_eq_sum (h₁ : ε * εinv = 1) (h₂ : εinv * ε = 1) {N : ℕ} :
    ∀ y : Module.End R X, (adOp ε ^ N) y = 0 →
      y * εinv = ∑ i ∈ Finset.range N, εinv ^ (i + 1) * (adOp ε ^ i) y := by
  induction N with
  | zero =>
    intro y hy
    rw [pow_zero, one_apply_eq_self] at hy
    rw [hy, zero_mul, Finset.sum_range_zero]
  | succ N ih =>
    intro y hy
    have hy' : (adOp ε ^ N) (adOp ε y) = 0 := by rw [← mul_apply_eq_comp, ← pow_succ]; exact hy
    -- `y εinv = εinv y + εinv ((ad ε) y) εinv`
    have h3 : y * εinv = εinv * y + εinv * (adOp ε y * εinv) := by
      have h4 : εinv * ((ε * y - y * ε) * εinv) = (εinv * ε) * y * εinv - εinv * y * (ε * εinv) := by noncomm_ring
      rw [adOp_apply, h4, h₂, h₁, one_mul, mul_one, add_sub_cancel]
    rw [h3, ih _ hy', Finset.mul_sum, Finset.sum_range_succ' _ N, pow_zero, one_apply_eq_self, zero_add, pow_one,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← pow_succ', pow_succ (adOp ε) i, mul_apply_eq_comp]

/-- **The Ore formula for an invertible operator**: if `ε` and `εinv` are inverse to each other and
`(ad ε)^N y = 0`, then `y εinv^k = ∑_{i<N} C(k+i-1, i) εinv^{k+i} (ad ε)^i y`. -/
theorem mul_inv_pow_eq_sum (h₁ : ε * εinv = 1) (h₂ : εinv * ε = 1) (y : Module.End R X) {N : ℕ}
    (hy : (adOp ε ^ N) y = 0) (k : ℕ) :
    y * εinv ^ k = ∑ i ∈ Finset.range N, ((k + i - 1).choose i : R) • (εinv ^ (k + i) * (adOp ε ^ i) y) := by
  induction k with
  | zero =>
    rcases N with _ | N
    · rw [pow_zero, one_apply_eq_self] at hy
      rw [hy, zero_mul, Finset.sum_range_zero]
    · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
        rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_succ_self, Nat.cast_zero, zero_smul]]
      simp
  | succ k ih =>
    -- move `εinv` through each term of the formula for `k`, then sum along the diagonals
    have h3 : ∀ i : ℕ, (adOp ε ^ i) y * εinv =
        ∑ j ∈ Finset.range N, εinv ^ (j + 1) * (adOp ε ^ (i + j)) y := fun i => by
      rw [mul_inv_eq_sum h₁ h₂ _ (by
        rw [← mul_apply_eq_comp, ← pow_add, adOp_pow_eq_zero_of_le hy (Nat.le_add_right N i)])]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_apply_eq_comp, ← pow_add, add_comm j i]
    have h4 : y * εinv ^ (k + 1) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((k + i - 1).choose i : R) • (εinv ^ (k + 1 + (i + j)) * (adOp ε ^ (i + j)) y) := by
      rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_assoc, h3, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← pow_add, show k + i + (j + 1) = k + 1 + (i + j) by omega]
    rw [h4, sum_range_sum_range_eq_sum_diag _ (fun i j h => by
      rw [adOp_pow_eq_zero_of_le hy h, mul_zero, smul_zero]) le_rfl le_rfl]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : ∀ i ∈ Finset.range (s + 1), i + (s - i) = s := fun i hi => by
      have := Finset.mem_range.mp hi; omega
    rw [Finset.sum_congr rfl fun i hi => by rw [hs' i hi], ← Finset.sum_smul, ← Nat.cast_sum,
      sum_range_choose_add_sub_one, show k + 1 + s - 1 = k + s by omega]

end Inverse

section Fractions

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M] (e : Module.End R M)

/-- The power `e^k` as an element of the Ore set of the powers of `e`. -/
def powS (k : ℕ) : powersSet e := ⟨adNilSelf e ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers _) k⟩

/-- **The fraction `m/e^k`** in the localization `M[e⁻¹]`. -/
def locDiv (m : M) (k : ℕ) : Loc e := m /ₒ powS e k

/-- **The class of the fraction `m/e^k`** in `T_e(M) = M[e⁻¹]/M`. -/
def twDiv (m : M) (k : ℕ) : Tw e := Submodule.Quotient.mk (locDiv e m k)

/-- **The inverse of `e` on `M[e⁻¹]`.** -/
def locInv : Module.End R (Loc e) :=
  ((LinearEquiv.ofBijective (locAct e (adNilSelf e)) (locAct_self_bijective e)).symm : Loc e →ₗ[R] Loc e)

variable {e}

/-- `e` times its inverse is the identity on `M[e⁻¹]`. -/
theorem locAct_self_mul_locInv : locAct e (adNilSelf e) * locInv e = 1 :=
  LinearMap.ext fun w => (LinearEquiv.ofBijective _ (locAct_self_bijective e)).apply_symm_apply w

/-- The inverse of `e` times `e` is the identity on `M[e⁻¹]`. -/
theorem locInv_mul_locAct_self : locInv e * locAct e (adNilSelf e) = 1 :=
  LinearMap.ext fun w => (LinearEquiv.ofBijective _ (locAct_self_bijective e)).symm_apply_apply w

/-- **`e^k (m/e^k) = m/1`.** -/
theorem locAct_pow_locDiv_self (m : M) (k : ℕ) : locAct e (adNilSelf e ^ k) (locDiv e m k) = locOf e m := by
  rw [locAct_apply, locDiv, locOf_apply, show adNilSelf e ^ k = ((powS e k : powersSet e) : adNil e) from rfl,
    ← oreDiv_one_smul, OreLocalization.smul_cancel]

/-- `e^{j+k} (m/e^k) = e^j m/1`. -/
theorem locAct_pow_add_locDiv (m : M) (j k : ℕ) :
    locAct e (adNilSelf e ^ (j + k)) (locDiv e m k) = locOf e ((e ^ j) m) := by
  rw [pow_add, locAct_mul, mul_apply_eq_comp, locAct_pow_locDiv_self, locAct_locOf, SubmonoidClass.coe_pow]

/-- The fraction with the denominator `e⁰` is the image of `m`. -/
theorem locDiv_zero (m : M) : locDiv e m 0 = locOf e m := by
  rw [locDiv, locOf_apply, show powS e 0 = 1 from Subtype.ext (pow_zero _)]

/-- The class of a fraction with the denominator `e⁰` is zero. -/
theorem twDiv_zero (m : M) : twDiv e m 0 = 0 := by
  rw [twDiv, locDiv_zero, Submodule.Quotient.mk_eq_zero]
  exact ⟨m, rfl⟩

/-- The fractions are linear in the numerator. -/
theorem locDiv_add (m m' : M) (k : ℕ) : locDiv e (m + m') k = locDiv e m k + locDiv e m' k :=
  add_oreDiv.symm

/-- The fractions are linear in the numerator. -/
theorem locDiv_smul (c : R) (m : M) (k : ℕ) : locDiv e (c • m) k = c • locDiv e m k := by
  apply locAct_pow_injective e k
  rw [map_smul, locAct_pow_locDiv_self, locAct_pow_locDiv_self, map_smul]

/-- The classes of the fractions are linear in the numerator. -/
theorem twDiv_add (m m' : M) (k : ℕ) : twDiv e (m + m') k = twDiv e m k + twDiv e m' k := by
  rw [twDiv, locDiv_add, Submodule.Quotient.mk_add]; rfl

/-- The classes of the fractions are linear in the numerator. -/
theorem twDiv_smul (c : R) (m : M) (k : ℕ) : twDiv e (c • m) k = c • twDiv e m k := by
  rw [twDiv, locDiv_smul, Submodule.Quotient.mk_smul]; rfl

/-- **Every vector of `M[e⁻¹]` is a fraction.** -/
theorem exists_locDiv (w : Loc e) : ∃ (m : M) (k : ℕ), w = locDiv e m k := by
  induction w using OreLocalization.ind with
  | c m s => exact ⟨m, powExp e s, by rw [locDiv, show powS e (powExp e s) = s from Subtype.ext (pow_powExp e s)]⟩

/-- Multiplication by `e^j` cancels `j` factors of the denominator. -/
theorem locAct_pow_locDiv (m : M) (j k : ℕ) : locAct e (adNilSelf e ^ j) (locDiv e m (j + k)) = locDiv e m k := by
  apply locAct_pow_injective e k
  rw [← mul_apply_eq_comp, ← locAct_mul, ← pow_add, add_comm k j, locAct_pow_locDiv_self, locAct_pow_locDiv_self]

/-- Numerator and denominator can be multiplied by `e^j`. -/
theorem locDiv_pow (m : M) (j k : ℕ) : locDiv e ((e ^ j) m) (j + k) = locDiv e m k := by
  apply locAct_pow_injective e (j + k)
  rw [locAct_pow_locDiv_self, locAct_pow_add_locDiv]

/-- **Equality of fractions**: `m/e^k = m'/e^{k'}` if and only if `e^{l+k'} m = e^{l+k} m'` for some `l`. -/
theorem locDiv_eq_locDiv_iff {m m' : M} {k k' : ℕ} :
    locDiv e m k = locDiv e m' k' ↔ ∃ l : ℕ, (e ^ (l + k')) m = (e ^ (l + k)) m' := by
  constructor
  · intro h
    -- multiply both sides by `e^{k+k'}`
    have h1 : locOf e ((e ^ k') m) = locOf e ((e ^ k) m') := by
      rw [← locAct_pow_add_locDiv m k' k, ← locAct_pow_add_locDiv m' k k', add_comm k k', h]
    rw [← sub_eq_zero, ← map_sub, locOf_eq_zero_iff] at h1
    obtain ⟨l, hl⟩ := h1
    refine ⟨l, ?_⟩
    rw [map_sub, sub_eq_zero, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add] at hl
    exact hl
  · rintro ⟨l, hl⟩
    rw [← locDiv_pow m (l + k') k, ← locDiv_pow m' (l + k) k', hl, show l + k' + k = l + k + k' by omega]

/-- The fraction `m/e^k` is `e^{-k}` applied to `m/1`. -/
theorem locDiv_eq_locInv_pow (m : M) (k : ℕ) : locDiv e m k = (locInv e ^ k) (locOf e m) := by
  apply locAct_pow_injective e k
  have hc : Commute (locAct e (adNilSelf e)) (locInv e) :=
    locAct_self_mul_locInv.trans locInv_mul_locAct_self.symm
  rw [locAct_pow_locDiv_self, ← mul_apply_eq_comp, locAct_pow, ← hc.mul_pow, locAct_self_mul_locInv, one_pow,
    one_apply_eq_self]

/-- The commutator with `e` commutes with the extension of the operators to `M[e⁻¹]`. -/
theorem adOp_locAct (x : adNil e) :
    adOp (locAct e (adNilSelf e)) (locAct e x) = locAct e ⟨adOp e x, adOp_mem_adNil x.2⟩ := by
  rw [adOp_apply, ← locAct_mul, ← locAct_mul, ← map_sub]
  rfl

/-- The powers of the commutator with `e` commute with the extension of the operators to `M[e⁻¹]`. -/
theorem adOp_pow_locAct (x : adNil e) (i : ℕ) :
    (adOp (locAct e (adNilSelf e)) ^ i) (locAct e x) =
      locAct e ⟨(adOp e ^ i) (x : Module.End R M), adOp_pow_mem_adNil x.2 i⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, adOp_locAct]
    congr 1
    exact Subtype.ext (show adOp e ((adOp e ^ i) (x : Module.End R M)) = (adOp e ^ (i + 1)) (x : Module.End R M) by
      rw [pow_succ', mul_apply_eq_comp])

/-- **The Ore formula.** For an operator `x ∈ adNil e` with `(ad e)^N x = 0`,
`x (m/e^k) = ∑_{i<N} C(k+i-1, i) ((ad e)^i x)(m) / e^{k+i}`. -/
theorem locAct_locDiv (x : adNil e) {N : ℕ} (hN : (adOp e ^ N) (x : Module.End R M) = 0) (m : M) (k : ℕ) :
    locAct e x (locDiv e m k) =
      ∑ i ∈ Finset.range N, (k + i - 1).choose i • locDiv e (((adOp e ^ i) (x : Module.End R M)) m) (k + i) := by
  have hN' : (adOp (locAct e (adNilSelf e)) ^ N) (locAct e x) = 0 := by
    rw [adOp_pow_locAct, show (⟨(adOp e ^ N) (x : Module.End R M), adOp_pow_mem_adNil x.2 N⟩ : adNil e) = 0 from
      Subtype.ext hN, map_zero]
  rw [locDiv_eq_locInv_pow, ← mul_apply_eq_comp,
    mul_inv_pow_eq_sum locAct_self_mul_locInv locInv_mul_locAct_self _ hN' k, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, adOp_pow_locAct, locAct_locOf, ← locDiv_eq_locInv_pow,
    Nat.cast_smul_eq_nsmul]

/-- **The Ore formula** on `T_e(M)`. -/
theorem twAct_twDiv (x : adNil e) {N : ℕ} (hN : (adOp e ^ N) (x : Module.End R M) = 0) (m : M) (k : ℕ) :
    twAct e x (twDiv e m k) =
      ∑ i ∈ Finset.range N, (k + i - 1).choose i • twDiv e (((adOp e ^ i) (x : Module.End R M)) m) (k + i) := by
  change (LinearMap.range (locOf e)).mkQ (locAct e x (locDiv e m k)) = _
  rw [locAct_locDiv x hN, map_sum]
  simp only [map_nsmul]
  rfl

/-- An operator that commutes with `e` acts on the numerators. -/
theorem locAct_locDiv_of_commute {x : Module.End R M} (h : Commute e x) (m : M) (k : ℕ) :
    locAct e ⟨x, mem_adNil_of_commute h⟩ (locDiv e m k) = locDiv e (x m) k := by
  rw [locAct_locDiv _ (N := 1) (by rw [pow_one, adOp_apply]; exact sub_eq_zero.mpr h.eq), Finset.sum_range_one]
  simp

/-- An operator that commutes with `e` acts on the numerators of the classes. -/
theorem twAct_twDiv_of_commute {x : Module.End R M} (h : Commute e x) (m : M) (k : ℕ) :
    twAct e ⟨x, mem_adNil_of_commute h⟩ (twDiv e m k) = twDiv e (x m) k :=
  congrArg Submodule.Quotient.mk (locAct_locDiv_of_commute h m k)

end Fractions

/-! ### Maps of localizations -/

section Maps

variable {R M M' : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {e : Module.End R M} {e' : Module.End R M'}

/-- A linear map that intertwines `e` and `e'` intertwines their powers. -/
theorem pow_apply_of_comp_eq {f : M →ₗ[R] M'} (hf : f ∘ₗ e = e' ∘ₗ f) (j : ℕ) (m : M) :
    f ((e ^ j) m) = (e' ^ j) (f m) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ' e, pow_succ' e', mul_apply_eq_comp, mul_apply_eq_comp, ← ih,
      ← LinearMap.comp_apply f e, hf, LinearMap.comp_apply]

/-- A linear map that intertwines `e` and `e'` maps equal fractions to equal fractions. -/
theorem locDiv_map_eq_of_eq {f : M →ₗ[R] M'} (hf : f ∘ₗ e = e' ∘ₗ f) {m m' : M} {k k' : ℕ}
    (h : locDiv e m k = locDiv e m' k') : locDiv e' (f m) k = locDiv e' (f m') k' := by
  obtain ⟨l, hl⟩ := locDiv_eq_locDiv_iff.mp h
  exact locDiv_eq_locDiv_iff.mpr ⟨l, by rw [← pow_apply_of_comp_eq hf, ← pow_apply_of_comp_eq hf, hl]⟩

/-- The function underlying the map of localizations: a vector, written as a chosen fraction `m/e^k`, is mapped to
`f(m)/e'^k`. -/
def locMapFun (f : M →ₗ[R] M') (w : Loc e) : Loc e' :=
  locDiv e' (f (exists_locDiv w).choose) (exists_locDiv w).choose_spec.choose

/-- The function underlying the map of localizations on fractions. -/
theorem locMapFun_locDiv {f : M →ₗ[R] M'} (hf : f ∘ₗ e = e' ∘ₗ f) (m : M) (k : ℕ) :
    locMapFun (e' := e') f (locDiv e m k) = locDiv e' (f m) k :=
  locDiv_map_eq_of_eq hf (exists_locDiv (locDiv e m k)).choose_spec.choose_spec.symm

/-- **The map of localizations** induced by a linear map `f` with `f ∘ e = e' ∘ f`: `m/e^k ↦ f(m)/e'^k`. -/
def locMap (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) : Loc e →ₗ[R] Loc e' where
  toFun := locMapFun f
  map_add' w₁ w₂ := by
    obtain ⟨m₁, k₁, rfl⟩ := exists_locDiv w₁
    obtain ⟨m₂, k₂, rfl⟩ := exists_locDiv w₂
    -- the common denominator `e^{k₁ + k₂}`
    rw [← locDiv_pow m₁ k₂ k₁, ← locDiv_pow m₂ k₁ k₂, add_comm k₁ k₂, ← locDiv_add, locMapFun_locDiv hf,
      locMapFun_locDiv hf, locMapFun_locDiv hf, map_add, locDiv_add]
  map_smul' c w := by
    obtain ⟨m, k, rfl⟩ := exists_locDiv w
    rw [← locDiv_smul, locMapFun_locDiv hf, locMapFun_locDiv hf, map_smul, locDiv_smul]
    rfl

/-- The map of localizations on fractions. -/
theorem locMap_locDiv (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) (m : M) (k : ℕ) :
    locMap f hf (locDiv e m k) = locDiv e' (f m) k :=
  locMapFun_locDiv hf m k

/-- The map of localizations maps the image of `M` to the image of `M'`. -/
theorem locMap_locOf (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) (m : M) :
    locMap f hf (locOf e m) = locOf e' (f m) := by
  rw [← locDiv_zero, locMap_locDiv, locDiv_zero]

/-- **The map of the twists `T_e(M) → T_{e'}(M')`** induced by a linear map `f` with `f ∘ e = e' ∘ f`. -/
def twMap (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) : Tw e →ₗ[R] Tw e' :=
  (LinearMap.range (locOf e)).mapQ (LinearMap.range (locOf e')) (locMap f hf) <| by
    rintro w ⟨m, rfl⟩
    exact ⟨f m, (locMap_locOf f hf m).symm⟩

/-- The map of the twists on the classes of fractions. -/
theorem twMap_twDiv (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) (m : M) (k : ℕ) :
    twMap f hf (twDiv e m k) = twDiv e' (f m) k :=
  congrArg Submodule.Quotient.mk (locMap_locDiv f hf m k)

/-- A linear map that intertwines `e, x` with `e', x'` intertwines the iterated commutators `(ad e)^i x` and
`(ad e')^i x'`. -/
theorem adOp_pow_apply_of_comp_eq {f : M →ₗ[R] M'} (hf : f ∘ₗ e = e' ∘ₗ f) {x : Module.End R M}
    {x' : Module.End R M'} (hx : f ∘ₗ x = x' ∘ₗ f) (i : ℕ) (m : M) :
    f ((adOp e ^ i) x m) = (adOp e' ^ i) x' (f m) := by
  induction i generalizing m with
  | zero => exact LinearMap.congr_fun hx m
  | succ i ih =>
    rw [pow_succ' (adOp e), pow_succ' (adOp e'), mul_apply_eq_comp, mul_apply_eq_comp, adOp_apply, adOp_apply,
      LinearMap.sub_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
      ← LinearMap.comp_apply f e, hf, LinearMap.comp_apply, ih, ih, ← LinearMap.comp_apply f e, hf,
      LinearMap.comp_apply]

/-- **The map of localizations intertwines the extended operators** of `x ∈ adNil e` and `x' ∈ adNil e'`, if `f`
intertwines `x` and `x'`. -/
theorem locMap_locAct (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) (x : adNil e) (x' : adNil e')
    (hx : f ∘ₗ (x : Module.End R M) = (x' : Module.End R M') ∘ₗ f) (w : Loc e) :
    locMap f hf (locAct e x w) = locAct e' x' (locMap f hf w) := by
  obtain ⟨m, k, rfl⟩ := exists_locDiv w
  obtain ⟨N, hN⟩ := x.2
  obtain ⟨N', hN'⟩ := x'.2
  -- both sides by the Ore formula with the common bound `N + N'`
  rw [locAct_locDiv x (adOp_pow_eq_zero_of_le hN (Nat.le_add_right N N')), locMap_locDiv,
    locAct_locDiv x' (adOp_pow_eq_zero_of_le hN' (Nat.le_add_left N' N)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, locMap_locDiv, adOp_pow_apply_of_comp_eq hf hx]

end Maps

/-! ### Functoriality for the twists of modules -/

section Modules

variable {R V V' M M' : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V'] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {S : VertexSuperModule R V M} {S' : VertexSuperModule R V' M'} {φ : VertexAlgHom R V V'}
  {f : M →ₗ[R] M'} (hfa : ∀ (n : ℤ) a v, f (S.act n a v) = S'.act n (φ a) (f v))

include hfa in
/-- A linear map that intertwines the modes intertwines the operators `u₍P₎` and `φ(u)₍P₎`. -/
theorem comp_act_eq (P : ℤ) (u : V) : f ∘ₗ S.act P u = S'.act P (φ u) ∘ₗ f :=
  LinearMap.ext fun v => hfa P u v

variable {u : V} (hu : proj (𝕜 := R) Parity.even u = u) (hu' : proj (𝕜 := R) Parity.even (φ u) = φ u) (P : ℤ)
  (hnil : IsAdNilpotent R u) (hnil' : IsAdNilpotent R (φ u))

/-- **Functoriality of the twist.** Let `f` intertwine the modes of the modules `S` over `V` and `S'` over
`V'` through a homomorphism `φ : V → V'`. Then the induced map `T_e(M) → T_{e'}(M')`, `e = u₍P₎`, `e' = φ(u)₍P₎`,
intertwines the modes of the twists. -/
theorem twMap_act (n : ℤ) (a : V) (w : Tw (S.act P u)) :
    twMap f (comp_act_eq hfa P u) ((twistModule S hu P hnil).act n a w) =
      (twistModule S' hu' P hnil').act n (φ a) (twMap f (comp_act_eq hfa P u) w) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact congrArg Submodule.Quotient.mk (locMap_locAct f (comp_act_eq hfa P u) (actAdNil S hu P hnil n a)
    (actAdNil S' hu' P hnil' n (φ a)) (comp_act_eq hfa n a) w)

end Modules

end VertexAlgebraTools.ModeLocalization
