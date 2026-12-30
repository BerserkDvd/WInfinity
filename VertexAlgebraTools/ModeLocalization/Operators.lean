module

public import VertexAlgebraTools.Algebra.LocallyFiniteOperators
public import VertexAlgebraTools.ModeLocalization.Fractions

/-!
# Operators on the twist of a module

Let `e` be an operator on a vector space `M`. The operators of `adNil e` act on `T_e(M) = M[e⁻¹]/M` (`twAct`). This file
collects the facts on this action that carry operators and their relations along the twist.

* `twAct_mul`, `twAct_one`, `twAct_zero`, `twAct_add_smul`, `twActHom`: **the action is a ring homomorphism** from
  `adNil e` to the operators on `T_e(M)`. So the commutator of two extensions is the extension of the commutator
  (`adOp_twAct`).
* `mem_adNil_of_comm_smul`: **an operator `D` with `[D, e] = c e` belongs to `adNil e`**, since `(ad e)² D = 0`.
* `twAct_comm_smul`: a relation `[x, y] = c y` holds for the extensions.
* `twistModule_act`, `twAct_comm_act`: let `M` be a module over a vertex superalgebra. The modes of its twist are the
  extensions of the modes of `M`, so every relation `[D, a₍ₙ₎] = c a₍ₙ₎` holds on the twist.
* `twDivLin`, `exists_twDiv`: the class `[m/e^k]` depends linearly on `m`, and every vector of `T_e(M)` is such a
  class.
* `twAct_twDiv_of_comm_smul`: **the extension of an operator with `[D, e] = c e`** on the classes:
  `D [m/e^k] = [D m/e^k] - k c [m/e^k]`.
* `iSup_jointEigen_twAct`: **joint eigenvectors.** If `M` is spanned by joint eigenvectors of `D` and `C` with integral
  eigenvalues, and `[D, e] = k e`, `[C, e] = l e` with integers `k`, `l`, then so is `T_e(M)`.
* `iSup_iInf_eigenspace_twAct`: the same for a family of operators, for example the zero modes of several currents.

*Proof.* The action is the action of `x/1` in the Ore localization of `adNil e`, which is a ring homomorphism. For an
operator with `[D, e] = c e` the Ore formula (`twAct_twDiv`) has two terms, because `(ad e) D = -c e` and
`(ad e)² D = 0`; the second term is `k [(-c e m)/e^{k+1}] = -k c [m/e^k]`. For the eigenvectors: every vector of
`T_e(M)` is a class `[m/e^K]`, the map `m ↦ [m/e^K]` is linear, and it maps the joint eigenspace of `(d, c)` into the
joint eigenspace of `(d - kK, c - lK)` (`twDiv_mem_eigenspace`). So the image of `M = ⨆ (joint eigenspaces)` lies in
the span of the joint eigenspaces of `T_e(M)`.

*Source.* For the Cartan subalgebra of an affine Lie algebra the formula for `D [m/e^k]` is in Lemma 4.11 of Futorny and
Křižka, arXiv:2002.05586v1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra

section Operators

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M] {e : Module.End R M}

/-- The action on `T_e(M)` is multiplicative. -/
theorem twAct_mul (x y : adNil e) : twAct e (x * y) = twAct e x * twAct e y := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, twAct_mk, mul_apply_eq_comp, locAct_mul]

/-- The action on `T_e(M)` maps the unit to the identity. -/
theorem twAct_one : twAct e 1 = 1 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, twAct_mk, locAct_one]
  rfl

/-- The action on `T_e(M)` is linear. -/
theorem twAct_add_smul (x y : adNil e) (c : R) : twAct e (x + c • y) = twAct e x + c • twAct e y := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, twAct_mk, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]

/-- The action on `T_e(M)` maps zero to zero. -/
theorem twAct_zero : twAct e 0 = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, twAct_mk, map_zero, LinearMap.zero_apply,
    Submodule.Quotient.mk_zero]

variable (e) in
/-- **The action on `T_e(M)` as a ring homomorphism** from `adNil e` to the operators on `T_e(M)`. -/
def twActHom : adNil e →+* Module.End R (Tw e) where
  toFun := twAct e
  map_one' := twAct_one
  map_mul' := twAct_mul
  map_zero' := twAct_zero
  map_add' x y := by simpa using twAct_add_smul x y 1

/-- The ring homomorphism `twActHom` is the action `twAct`. -/
theorem twActHom_apply (x : adNil e) : twActHom e x = twAct e x := rfl

/-- **The adjoint action of the extensions**: `[x, y]` on `T_e(M)` is the extension of `[x, y]`. -/
theorem adOp_twAct (x y : adNil e) : adOp (twAct e x) (twAct e y) = twAct e (x * y - y * x) := by
  rw [adOp_apply, ← twActHom_apply, ← twActHom_apply, ← twActHom_apply, map_sub, map_mul, map_mul]

/-- **An operator with `[D, e] = c e` belongs to `adNil e`**: `(ad e)² D = 0`. -/
theorem mem_adNil_of_comm_smul {D : Module.End R M} {c : R} (h : D * e = e * D + c • e) : D ∈ adNil e := by
  refine mem_adNil.mpr ⟨2, ?_⟩
  have h1 : adOp e D = -(c • e) := by rw [adOp_apply, h]; abel
  rw [pow_two, mul_apply_eq_comp, h1, map_neg, map_smul, adOp_apply, sub_self, smul_zero, neg_zero]

/-- **A commutation relation `[x, y] = c y` holds on `T_e(M)`.** -/
theorem twAct_comm_smul {x y : adNil e} {c : R}
    (h : (x : Module.End R M) * y = y * x + c • (y : Module.End R M)) :
    twAct e x * twAct e y = twAct e y * twAct e x + c • twAct e y := by
  have h1 : x * y = y * x + c • y := Subtype.ext h
  rw [← twAct_mul, ← twAct_mul, h1, twAct_add_smul]

variable (e) in
/-- **The class `[m/e^k]` as a linear map of the numerator `m`**, for a fixed exponent `k`. -/
def twDivLin (k : ℕ) : M →ₗ[R] Tw e where
  toFun m := twDiv e m k
  map_add' m m' := by rw [twDiv, twDiv, twDiv, locDiv_add, Submodule.Quotient.mk_add]
  map_smul' a m := by rw [twDiv, twDiv, locDiv_smul, Submodule.Quotient.mk_smul, RingHom.id_apply]

/-- The linear map `m ↦ [m/e^k]` on a vector. -/
theorem twDivLin_apply (k : ℕ) (m : M) : twDivLin e k m = twDiv e m k := rfl

/-- **Every vector of `T_e(M)` is the class of a fraction** `[m/e^k]`. -/
theorem exists_twDiv (w : Tw e) : ∃ (m : M) (k : ℕ), w = twDiv e m k := by
  obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨m, k, rfl⟩ := exists_locDiv w₀
  exact ⟨m, k, rfl⟩

/-- **The extension of an operator with `[D, e] = c e` on the classes of fractions**:
`D [m/e^k] = [D m/e^k] - k c [m/e^k]`. This is the Ore formula with `(ad e) D = -c e` and `(ad e)² D = 0`. -/
theorem twAct_twDiv_of_comm_smul {D : Module.End R M} {c : R} (h : D * e = e * D + c • e) (m : M) (k : ℕ) :
    twAct e ⟨D, mem_adNil_of_comm_smul h⟩ (twDiv e m k) = twDiv e (D m) k - ((k : R) * c) • twDiv e m k := by
  have h1 : adOp e D = -(c • e) := by rw [adOp_apply, h]; abel
  have h2 : (adOp e ^ 2) D = 0 := by
    rw [pow_two, mul_apply_eq_comp, h1, map_neg, map_smul, adOp_apply, sub_self, smul_zero, neg_zero]
  -- the two terms of the Ore formula; in the second one the factor `e` cancels one power of the denominator
  have h3 : twDiv e (e m) (k + 1) = twDiv e m k := by
    rw [twDiv, twDiv, ← locDiv_pow (e := e) m 1 k, pow_one, add_comm]
  rw [twAct_twDiv (e := e) ⟨D, mem_adNil_of_comm_smul h⟩ h2, Finset.sum_range_succ, Finset.sum_range_one]
  change (k + 0 - 1).choose 0 • twDiv e ((adOp e ^ 0) D m) (k + 0) +
      (k + 1 - 1).choose 1 • twDiv e ((adOp e ^ 1) D m) (k + 1) = _
  have h4 : twDiv e ((-(c • e)) m) (k + 1) = -(c • twDiv e m k) := by
    rw [LinearMap.neg_apply, LinearMap.smul_apply, ← twDivLin_apply, map_neg, map_smul, twDivLin_apply, h3]
  rw [pow_zero, one_apply_eq_self, pow_one, h1, Nat.choose_zero_right, one_smul, add_zero, Nat.add_sub_cancel,
    Nat.choose_one_right, h4, sub_eq_add_neg]
  congr 1
  refine (Nat.cast_smul_eq_nsmul R k (-(c • twDiv e m k))).symm.trans ?_
  rw [smul_neg, smul_smul]

/-- An eigenvector of `D` gives an eigenvector of the extension: if `D m = d m`, then
`D [m/e^k] = (d - k c) [m/e^k]`. -/
theorem twDiv_mem_eigenspace {D : Module.End R M} {c : R} (h : D * e = e * D + c • e) {d : R} {m : M}
    (hm : m ∈ Module.End.eigenspace D d) (k : ℕ) :
    twDiv e m k ∈ Module.End.eigenspace (twAct e ⟨D, mem_adNil_of_comm_smul h⟩) (d - k * c) := by
  rw [Module.End.mem_eigenspace_iff] at hm ⊢
  rw [twAct_twDiv_of_comm_smul h, hm, ← twDivLin_apply, map_smul, twDivLin_apply, sub_smul]

/-- **Joint eigenvectors on `T_e(M)`.** If `M` is spanned by joint eigenvectors of `D` and `C` with integral
eigenvalues, and `[D, e] = k e`, `[C, e] = l e` with integers `k` and `l`, then `T_e(M)` is spanned by joint
eigenvectors of the extended operators with integral eigenvalues: `[v/e^K]` has the eigenvalues `(d - kK, c - lK)`
if `v` has `(d, c)`. -/
theorem iSup_jointEigen_twAct {D C : Module.End R M} {k l : ℤ} (hD : D * e = e * D + (k : R) • e)
    (hC : C * e = e * C + (l : R) • e) (h : ⨆ d : ℤ, ⨆ c : ℤ, jointEigen D C d c = ⊤) :
    ⨆ d : ℤ, ⨆ c : ℤ, jointEigen (twAct e ⟨D, mem_adNil_of_comm_smul hD⟩)
      (twAct e ⟨C, mem_adNil_of_comm_smul hC⟩) d c = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨m, K, rfl⟩ := exists_twDiv w
  -- the map `m ↦ [m/e^K]` maps the joint eigenspace of `(d, c)` into that of `(d - kK, c - lK)`
  have h1 : ∀ d c : ℤ, (jointEigen D C d c).map (twDivLin e K) ≤
      ⨆ d : ℤ, ⨆ c : ℤ, jointEigen (twAct e ⟨D, mem_adNil_of_comm_smul hD⟩)
        (twAct e ⟨C, mem_adNil_of_comm_smul hC⟩) d c := by
    rintro d c _ ⟨v, hv, rfl⟩
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    refine Submodule.mem_iSup_of_mem (d - K * k) (Submodule.mem_iSup_of_mem (c - K * l) ?_)
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have := twDiv_mem_eigenspace hD hv1 K
      push_cast
      exact this
    · have := twDiv_mem_eigenspace hC hv2 K
      push_cast
      exact this
  have h2 : (⊤ : Submodule R M).map (twDivLin e K) ≤
      ⨆ d : ℤ, ⨆ c : ℤ, jointEigen (twAct e ⟨D, mem_adNil_of_comm_smul hD⟩)
        (twAct e ⟨C, mem_adNil_of_comm_smul hC⟩) d c := by
    rw [← h, Submodule.map_iSup]
    exact iSup_le fun d => by rw [Submodule.map_iSup]; exact iSup_le fun c => h1 d c
  exact h2 ⟨m, Submodule.mem_top, rfl⟩

/-- **Weights on `T_e(M)`**, for a family of operators: if `M` is spanned by the joint eigenvectors of the `D i` with
integral eigenvalues, and `[D i, e] = k i • e` with integers `k i`, then so is `T_e(M)`. For example `e` can be a mode
`u₍P₎`, and `D i` the zero mode of a current for which `u` has the charge `k i`. -/
theorem iSup_iInf_eigenspace_twAct {ι : Type*} {D : ι → Module.End R M} {k : ι → ℤ}
    (hD : ∀ i, D i * e = e * D i + (k i : R) • e)
    (h : ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (l i : R) = ⊤) :
    ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace (twAct e ⟨D i, mem_adNil_of_comm_smul (hD i)⟩) (l i : R) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨m, K, rfl⟩ := exists_twDiv w
  -- the map `m ↦ [m/e^K]` maps the joint eigenspace of `l` into that of `l - K k`
  have h1 : ∀ l : ι → ℤ, (⨅ i, Module.End.eigenspace (D i) (l i : R)).map (twDivLin e K) ≤
      ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace (twAct e ⟨D i, mem_adNil_of_comm_smul (hD i)⟩) (l i : R) := by
    rintro l _ ⟨v, hv, rfl⟩
    refine Submodule.mem_iSup_of_mem (fun i => l i - K * k i) (Submodule.mem_iInf _ |>.mpr fun i => ?_)
    have := twDiv_mem_eigenspace (hD i) ((Submodule.mem_iInf _).mp hv i) K
    push_cast
    exact this
  have h2 : (⊤ : Submodule R M).map (twDivLin e K) ≤
      ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace (twAct e ⟨D i, mem_adNil_of_comm_smul (hD i)⟩) (l i : R) := by
    rw [← h, Submodule.map_iSup]
    exact iSup_le h1
  exact h2 ⟨m, Submodule.mem_top, rfl⟩

end Operators

/-! ### Modes on the twist of a module -/

section Modes

variable {R V M : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M) {u : V} (hu : proj (𝕜 := R) Parity.even u = u)
  (P : ℤ) (hnil : IsAdNilpotent R u)

/-- **The modes of the twist are the extensions of the modes of `S`.** -/
theorem twistModule_act (n : ℤ) (a : V) :
    (twistModule S hu P hnil).act n a = twAct (S.act P u) (actAdNil S hu P hnil n a) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  rfl

/-- **A relation `[D, a₍ₙ₎] = c a₍ₙ₎` holds on the twist**, for an operator `D ∈ adNil e`. -/
theorem twAct_comm_act {D : Module.End R M} (hD : D ∈ adNil (S.act P u)) {n : ℤ} {a : V} {c : R}
    (h : D * S.act n a = S.act n a * D + c • S.act n a) :
    twAct _ ⟨D, hD⟩ * (twistModule S hu P hnil).act n a =
      (twistModule S hu P hnil).act n a * twAct _ ⟨D, hD⟩ + c • (twistModule S hu P hnil).act n a := by
  rw [twistModule_act]
  exact twAct_comm_smul h

end Modes

end VertexAlgebraTools.ModeLocalization
