module

public import VertexAlgebraTools.Modules.SignOperators
public import VertexAlgebraTools.Modules.LoopModules
public import VertexAlgebraTools.Modules.ShiftedModes
public import VertexAlgebraTools.OperatorProducts.TensorProducts

/-!
# Spectral flows of modules

Let `D` be a list of linear operator products between generators `a`, and `V = Voa D`. A spectral flow of `D`
(`LinearOPE.SpectralFlow`) consists of integral charges `q_a`, which are additive in the operator products, and of
numbers `κ_a`, such that the replacement

    a₍ₙ₎ ↦ a₍ₙ₊q_a₎ + κ_a δ_{n,0}

is compatible with the commutation relations of the modes. In terms of fields it is `a(z) ↦ z^{q_a} a(z) + κ_a z⁻¹`. For
example, let `h` be an even linear combination of the generators such that the zero mode `h₍₀₎` has the integral
eigenvalues `q_a` on the generators, and let `h₍₁₎a = κ_a |0⟩`. Then this is the spectral flow by `h`: the new fields
are `Y(Δ(h,z)a, z)` with Li's operator `Δ(h,z)`.

* `LinearOPE.SpectralFlow.ofCharacter`: the spectral flow by a character, that is, by a linear function that vanishes on
  the simple poles of the operator products and on the odd generators. The charges are zero, and the numbers `κ_a` are
  the values of the character. The case of the character zero is the trivial flow `LinearOPE.SpectralFlow.zero`.
* `LinearOPE.SpectralFlow.sum`: two flows of two lists of operator products give a flow of the union of the lists.
* `LinearOPE.SpectralFlow.module`: **the flow of a module.** A spectral flow turns every module `M` over `V` into
  another module over `V` on the same space. The modes of the generators are replaced as above
  (`SpectralFlow.module_gen`).
* `LinearOPE.SpectralFlow.module_eq_self`: if all charges and all numbers `κ_a` are zero, then the module does not
  change.
* `LinearOPE.SpectralFlow.map_module_act`: let `f` be a homomorphism between two algebras `Voa D` and `Voa D'` that maps
  the generators to generators with the same charges and constants. If a linear map between two modules is compatible
  with the modes of the generators, then it is compatible with the modes of all elements for the modules with flows.
* `ModuleSign.flow`: a sign operator of a module is a sign operator of all spectral flows of the module.

*Proof of the existence of the module.* Every module over `V` is also a module over the loop algebra `V ⊗ R[t, t⁻¹]`,
where `t` acts as the coordinate: the element `a t^k` has the modes `(a t^k)₍ₙ₎ = a₍ₙ₊ₖ₎` (`VertexSuperModule.loop`).
The replacement above is the action of the elements

    a t^{q_a} + κ_a t⁻¹

of the loop algebra (`SpectralFlow.loopGen`). By the formula for the products in the loop algebra,

    (a t^p)₍₀₎(b t^q) = (a₍₀₎b) t^{p+q} + p (a₍₁₎b) t^{p+q-1},    (a t^p)₍₁₎(b t^q) = (a₍₁₎b) t^{p+q},

and the conditions on the charges and on the numbers `κ_a` say that these elements have the operator products `D` again
(`SpectralFlow.hasOPE_loopGen`). So by the universal property of `V` there is a homomorphism from `V` to the loop
algebra that maps `a` to `a t^{q_a} + κ_a t⁻¹`, and the flow of the module is the restriction along this homomorphism.

The other statements can be checked for the generators, see `Modules.SuperGenerators`. In particular a module structure
is determined by the modes of the generators. The modes of other elements of `V` in the flow of a module can be
calculated with the formulas of `Modules.ShiftedModes`. For the flow by a current `h` and the elements `x` with
`h₍₀₎x = 0` there is a closed formula, see `Modules.SpectralFlowByCurrent`.

*Sources.* For affine `sl(2)` this is (II.7) of Feigin, Semikhatov and Tipunin, arXiv:hep-th/9701043v3, who refer to
Bardakçi and Halpern, Phys. Rev. D 3 (1971), 2493–2506. For the N = 2 superconformal algebra see Schwimmer and Seiberg,
Phys. Lett. B 184 (1987), 191–196. Li's operator `Δ(h,z)` is (5.7) of arXiv:q-alg/9504022v1 and (2.24) of
arXiv:q-alg/9504026v1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE LaurentVoa
open scoped TensorProduct

variable {R G : Type*} [CommRing R] [Algebra ℚ R]

/-- **A spectral flow of a list of linear operator products**: integral charges `q_a` and numbers `κ_a` for the
generators `a` such that the relations of the modes are preserved if one replaces `a₍ₙ₎` by `a₍ₙ₊q_a₎ + κ_a δ_{n,0}`. -/
structure LinearOPE.SpectralFlow (D : LinearOPE R G) where
  /-- The charge `q_a` of a generator. -/
  charge : G → ℤ
  /-- The number `κ_a` for a generator. -/
  const : G → R
  /-- The charges are additive in the linear terms of the operator products. -/
  lin : ∀ a b, ∀ c ∈ (D.lin a b).support, charge c = charge a + charge b
  /-- If the vacuum occurs in the simple pole of two generators, then the sum of their charges is zero. -/
  simple : ∀ a b, D.simple a b ≠ 0 → charge a + charge b = 0
  /-- If the operator product of two generators has a double pole, then the sum of their charges is zero. -/
  double : ∀ a b, D.double a b ≠ 0 → charge a + charge b = 0
  /-- Only generators of the charge zero have a constant. -/
  const_charge : ∀ a, charge a ≠ 0 → const a = 0
  /-- Only even generators have a constant. -/
  const_par : ∀ a, D.par a = Parity.odd → const a = 0
  /-- The compatibility of the constants with the operator products: `κ_{[a,b]} = q_a (a,b)` for `q_a + q_b = 0`, where
`[a,b]` is the linear part of the simple pole and `(a,b)` the coefficient of the double pole. -/
  const_lin : ∀ a b, charge a + charge b = 0 →
    Finsupp.linearCombination R const (D.lin a b) = (charge a : R) * D.double a b

namespace LinearOPE.SpectralFlow

variable {D : LinearOPE R G}

/-! ### Examples -/

omit [Algebra ℚ R] in
/-- **The spectral flow by a character** `χ`, a linear function on the span of the generators that vanishes on the
simple poles of the operator products and on the odd generators. The charges are zero, so the flow of a module differs
from the module only by the numbers `χ(a)` in the zero modes. -/
def ofCharacter (χ : G → R) (h₁ : ∀ a b, Finsupp.linearCombination R χ (D.lin a b) = 0)
    (h₂ : ∀ a, D.par a = Parity.odd → χ a = 0) : D.SpectralFlow where
  charge _ := 0
  const := χ
  lin _ _ _ _ := (add_zero 0).symm
  simple _ _ _ := add_zero 0
  double _ _ _ := add_zero 0
  const_charge _ h := absurd rfl h
  const_par := h₂
  const_lin a b _ := by rw [h₁, Int.cast_zero, zero_mul]

omit [Algebra ℚ R] in
/-- The charges of the flow by a character are zero. -/
@[simp] theorem ofCharacter_charge (χ : G → R) (h₁ : ∀ a b, Finsupp.linearCombination R χ (D.lin a b) = 0)
    (h₂ : ∀ a, D.par a = Parity.odd → χ a = 0) (a : G) : (ofCharacter χ h₁ h₂).charge a = 0 := rfl

omit [Algebra ℚ R] in
variable (D) in
/-- **The trivial flow** of a list of operator products: all charges and all constants are zero. -/
def zero : D.SpectralFlow := ofCharacter (fun _ => 0) (fun _ _ => linComb_eq_zero (fun _ => rfl) _) fun _ _ => rfl

omit [Algebra ℚ R] in
/-- **The flow of the union of two lists of operator products** that is given by a flow of each of the two lists. The
charges and the constants of the generators do not change. -/
def sum {G₁ G₂ : Type*} {D₁ : LinearOPE R G₁} {D₂ : LinearOPE R G₂} (F₁ : D₁.SpectralFlow) (F₂ : D₂.SpectralFlow) :
    (D₁.sum D₂).SpectralFlow where
  charge := Sum.elim F₁.charge F₂.charge
  const := Sum.elim F₁.const F₂.const
  lin := by
    classical
    rintro (a | a) (b | b) c hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact F₁.lin a b d hd
    · exact absurd hc (Finset.notMem_empty _)
    · exact absurd hc (Finset.notMem_empty _)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact F₂.lin a b d hd
  simple := by
    rintro (a | a) (b | b) h
    · exact F₁.simple a b h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact F₂.simple a b h
  double := by
    rintro (a | a) (b | b) h
    · exact F₁.double a b h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact F₂.double a b h
  const_charge := by
    rintro (a | a) h
    · exact F₁.const_charge a h
    · exact F₂.const_charge a h
  const_par := by
    rintro (a | a) h
    · exact F₁.const_par a h
    · exact F₂.const_par a h
  const_lin := by
    rintro (a | a) (b | b) h
    · exact (Finsupp.linearCombination_mapDomain R _ _).trans (F₁.const_lin a b h)
    · exact (map_zero _).trans (mul_zero _).symm
    · exact (map_zero _).trans (mul_zero _).symm
    · exact (Finsupp.linearCombination_mapDomain R _ _).trans (F₂.const_lin a b h)

variable (F : D.SpectralFlow)

/-! ### The generators in the loop algebra -/

/-- The element `a t^{q_a} + κ_a t⁻¹` of the loop algebra `Voa D ⊗ R[t, t⁻¹]` for a generator `a`. -/
def loopGen (a : G) : D.Voa ⊗[R] LaurentVoa R :=
  Voa.gen D a ⊗ₜ mono R (F.charge a) + F.const a • vac (𝕜 := R) ⊗ₜ mono R (-1)

/-- The products of the elements `a t^{q_a} + κ_a t⁻¹` for `n ≥ 0`: `(a₍ₙ₎b) t^{q_a+q_b} + q_a (a₍ₙ₊₁₎b) t^{q_a+q_b-1}`.
The terms `κ_a t⁻¹` do not contribute. -/
private theorem loopGen_prod (a b : G) {n : ℤ} (hn : 0 ≤ n) : prod (𝕜 := R) n (F.loopGen a) (F.loopGen b) =
    prod (𝕜 := R) n (Voa.gen D a) (Voa.gen D b) ⊗ₜ mono R (F.charge a + F.charge b) +
      (F.charge a : R) • prod (𝕜 := R) (n + 1) (Voa.gen D a) (Voa.gen D b) ⊗ₜ
        mono R (F.charge a + F.charge b - 1) := by
  have h₁ : ∀ (x : D.Voa) (q : ℤ),
      prod (𝕜 := R) n (vac (𝕜 := R) (V := D.Voa) ⊗ₜ[R] mono R (-1)) (x ⊗ₜ[R] mono R q) = 0 := fun x q => by
    rw [prod_tmul_mono]
    exact finiteSum_eq_zero fun i => by rw [vac_prod_ne _ _ (by omega), TensorProduct.zero_tmul, smul_zero]
  have h₂ : ∀ (x : D.Voa) (p q : ℤ),
      prod (𝕜 := R) n (x ⊗ₜ[R] mono R p) (vac (𝕜 := R) (V := D.Voa) ⊗ₜ[R] mono R q) = 0 := fun x p q => by
    rw [prod_tmul_mono]
    exact finiteSum_eq_zero fun i => by rw [prod_vac_nonneg _ _ (by omega), TensorProduct.zero_tmul, smul_zero]
  rw [loopGen, loopGen, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, h₁, h₁, h₂, smul_zero, smul_zero, add_zero, add_zero, add_zero,
    prod_tmul_mono, finiteSum_eq_sum_range (N := 2), Finset.sum_range_succ, Finset.sum_range_one,
    genChoose_zero_right, genChoose_one_right, one_smul, Nat.cast_zero, add_zero, sub_zero, Nat.cast_one]
  intro i hi
  rw [(gen_hasOPE D).ge_two a b _ (by omega), TensorProduct.zero_tmul, smul_zero]

/-- **The elements `a t^{q_a} + κ_a t⁻¹` of the loop algebra have the operator products `D`.** -/
theorem hasOPE_loopGen : HasOPE D F.loopGen where
  homog a := by
    have h := tensorProj_tmul_homog (Voa.gen_homog D a) (proj_even (mono R (F.charge a)))
    have h' := tensorProj_tmul_homog (proj_vac (𝕜 := R) (V := D.Voa)) (proj_even (mono R (-1)))
    rw [Parity.add_even] at h h'
    change tensorProj (D.par a) (_ + _) = _
    rw [map_add, h, loopGen]
    congr 1
    cases hp : D.par a with
    | even => rw [map_smul, h']
    | odd => rw [F.const_par a hp, zero_smul, map_zero]
  zero a b := by
    have hO := gen_hasOPE D
    -- the terms `c t^{q_c}` and `κ_c t⁻¹` of the linear part
    have h₁ : Finsupp.linearCombination R (fun c => Voa.gen D c ⊗ₜ[R] mono R (F.charge c)) (D.lin a b) =
        Finsupp.linearCombination R (Voa.gen D) (D.lin a b) ⊗ₜ mono R (F.charge a + F.charge b) := by
      refine Eq.trans ?_ (map_linComb ((TensorProduct.mk R D.Voa (LaurentVoa R)).flip
        (mono R (F.charge a + F.charge b))) (Voa.gen D) (D.lin a b)).symm
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [F.lin a b c hc]
      rfl
    have h₂ : ∀ y : D.Voa ⊗[R] LaurentVoa R, Finsupp.linearCombination R (fun c => F.const c • y) (D.lin a b) =
        Finsupp.linearCombination R F.const (D.lin a b) • y := fun y =>
      (map_linComb (LinearMap.toSpanSingleton R _ y) F.const (D.lin a b)).symm
    have h₃ : F.loopGen = fun c => Voa.gen D c ⊗ₜ[R] mono R (F.charge c) + F.const c • vac (𝕜 := R) ⊗ₜ mono R (-1) :=
      rfl
    rw [F.loopGen_prod a b le_rfl, hO.zero, zero_add, hO.one, h₃, linComb_add, h₁, h₂, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_smul]
    by_cases h : F.charge a + F.charge b = 0
    · rw [F.const_lin a b h, h, zero_sub, add_right_comm]
      rfl
    · -- the vacuum does not occur in the operator product
      have h₄ : Finsupp.linearCombination R F.const (D.lin a b) = 0 := by
        rw [Finsupp.linearCombination_apply]
        exact Finset.sum_eq_zero fun c hc =>
          (congrArg _ (F.const_charge c (by rw [F.lin a b c hc]; exact h))).trans (smul_zero _)
      rw [h₄, not_not.mp fun h' => h (F.simple a b h'), not_not.mp fun h' => h (F.double a b h'), mul_zero, zero_smul,
        zero_smul, zero_smul, zero_smul]
  one a b := by
    have hO := gen_hasOPE D
    rw [F.loopGen_prod a b zero_le_one, hO.one, hO.ge_two a b _ (by omega), TensorProduct.zero_tmul, smul_zero,
      add_zero, ← TensorProduct.smul_tmul']
    by_cases h : D.double a b = 0
    · rw [h, zero_smul, zero_smul]
    · rw [F.double a b h]
      rfl
  ge_two a b n hn := by
    have hO := gen_hasOPE D
    rw [F.loopGen_prod a b (by omega), hO.ge_two a b n hn, hO.ge_two a b _ (by omega), TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, smul_zero, add_zero]

/-! ### The flow of a module -/

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **The spectral flow of a module**: the module over `Voa D` on the same space for which the generator `a` acts by
`a₍ₙ₊q_a₎ + κ_a δ_{n,0}` (`SpectralFlow.module_gen`). It is the restriction of the loop module along the homomorphism
from `Voa D` to the loop algebra that maps `a` to `a t^{q_a} + κ_a t⁻¹`. -/
def module (S : VertexSuperModule R D.Voa M) : VertexSuperModule R D.Voa M := S.loop.comap F.hasOPE_loopGen.lift

/-- **The modes of the generators in the spectral flow of a module.** -/
theorem module_gen (S : VertexSuperModule R D.Voa M) (n : ℤ) (a : G) (v : M) :
    (F.module S).act n (Voa.gen D a) v =
      S.act (n + F.charge a) (Voa.gen D a) v + if n = 0 then F.const a • v else 0 := by
  rw [module, VertexSuperModule.comap_act, HasOPE.lift_gen, loopGen, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, VertexSuperModule.loop_act_tmul, VertexSuperModule.loop_act_tmul]
  split_ifs with hn
  · rw [hn, zero_add, zero_add, S.vac_neg_one]
  · rw [S.vac_ne _ _ (by omega), smul_zero]

/-- A spectral flow with the charges zero and with the constants zero does not change a module. -/
theorem module_eq_self (h₁ : ∀ a, F.charge a = 0) (h₂ : ∀ a, F.const a = 0) (S : VertexSuperModule R D.Voa M) :
    F.module S = S :=
  VertexSuperModule.ext_of_gen fun a n v => by
    rw [module_gen, h₁, h₂, zero_smul, ite_self, add_zero, add_zero]

/-- **Linear maps between modules with flows.** Let `F` and `F'` be spectral flows of the lists `D` and `D'`, and let
`f : Voa D → Voa D'` be a homomorphism that maps every generator `a` to a generator `i(a)` with the same charge and the
same constant. If a linear map `θ` intertwines the modes of the generators `a` and `i(a)` on two modules, then it
intertwines the modes of `x` and `f(x)` on the modules with flows, for all `x`. -/
theorem map_module_act {G' M' : Type*} {D' : LinearOPE R G'} {F : D.SpectralFlow} {F' : D'.SpectralFlow}
    [AddCommGroup M'] [Module R M']
    {S : VertexSuperModule R D.Voa M} {S' : VertexSuperModule R D'.Voa M'} {f : VertexAlgHom R D.Voa D'.Voa}
    {i : G → G'} (hf : ∀ a, f (Voa.gen D a) = Voa.gen D' (i a)) (h₁ : ∀ a, F'.charge (i a) = F.charge a)
    (h₂ : ∀ a, F'.const (i a) = F.const a) {θ : M →ₗ[R] M'}
    (hθ : ∀ a m v, θ (S.act m (Voa.gen D a) v) = S'.act m (Voa.gen D' (i a)) (θ v)) (m : ℤ) (x : D.Voa) (v : M) :
    θ ((F.module S).act m x v) = (F'.module S').act m (f x) (θ v) := by
  refine VertexSuperModule.map_act_of_gen (S := F.module S) (S' := (F'.module S').comap f) (N := ⊤)
    (fun _ _ _ _ => trivial) (fun a n v _ => ?_) x m trivial
  rw [VertexSuperModule.comap_act, hf, module_gen, module_gen, h₁, h₂, map_add, hθ]
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

end LinearOPE.SpectralFlow

/-! ### Sign operators -/

/-- **The spectral flows of a module have the same sign operators.** -/
def ModuleSign.flow {K G M : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} [AddCommGroup M] [Module K M]
    {S : VertexSuperModule K D.Voa M} (σ : VertexAlgebraTools.ModuleSign S) (F : D.SpectralFlow) :
    VertexAlgebraTools.ModuleSign (F.module S) :=
  .ofGen _ σ.sign σ.sign_sign fun a n x => by
    rw [F.module_gen, F.module_gen, map_add, σ.sign_act _ (Voa.gen_homog D a), smul_add]
    refine congrArg _ ?_
    split_ifs
    · cases hp : D.par a with
      | even => rw [Parity.koszulSign_even_left, one_smul, map_smul]
      | odd => rw [F.const_par a hp, zero_smul, zero_smul, map_zero, smul_zero]
    · rw [map_zero, smul_zero]

end VertexAlgebraTools
