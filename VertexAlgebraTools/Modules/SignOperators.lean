module

public import VertexAlgebraTools.Modules.SuperGenerators
public import VertexAlgebraTools.OperatorProducts.TensorEvaluations

/-!
# Sign operators of modules over vertex superalgebras

The structure `VertexSuperModule` does not contain a parity of the vectors of a module. In a tensor product of two
modules an odd element of the second algebra is moved past the vectors of the first module, and there one needs the
signs `(-1)^{|x|}` of these vectors `x`. In this library they are given by an operator.

* `ModuleSign S`: **a sign operator** of a module `S`, that is, a linear map `σ` with `σ² = 1` and
  `σ(a₍ₙ₎x) = (-1)^{|a|} a₍ₙ₎σ(x)` for homogeneous `a`. It is the operator `x ↦ (-1)^{|x|} x` for a parity on the space
  of the module that is compatible with the action.
* `ModuleSign.pow`: the operator `σ^q` for a parity `q`, that is `x ↦ (-1)^{q|x|} x`. For even elements `a` the modes
  `a₍ₙ₎` commute with it (`ModuleSign.pow_act_even`).
* `ModuleSign.comap`: a sign operator of a module is a sign operator of the restriction along a homomorphism.
* `ModuleSign.restrict`: the restriction of a sign operator to a subspace that is stable under all modes and under the
  sign operator.
* `ModuleSign.adjoint`, `ModuleSign.ofHom`: the operator `v ↦ (-1)^{|v|} v` of a vertex superalgebra `V'` is a sign
  operator of the adjoint module, and of `V'` as a module over a vertex superalgebra `V` that acts through a
  homomorphism `V → V'`.
* `ModuleSign.ofGen`: for modules over `Voa D` the condition can be checked for the modes of the generators.
* `signTwistHom`: the operators `v ↦ (-1)^{q|v|} v` are automorphisms of a vertex superalgebra. Homomorphisms of vertex
  superalgebras commute with them (`map_signTwist`).

Other files contain the sign operators of the spectral flows of a module (`ModuleSign.flow`), of a tensor product of two
modules (`ModuleSign.tensor`), of the localization of a module at a mode (`ModuleSign.loc`), and of the cohomology of a
module over a BRST complex (`ComplexModule.signH`).

*Proof of the statement on the generators.* The condition says that `σ` is a homomorphism from the module to the module
that is twisted by the parity automorphism `a ↦ (-1)^{|a|} a`. Homomorphisms can be checked on the generators
(`VertexSuperModule.map_act_of_gen`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### The parity automorphism -/

section Twist

variable {K V W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- Homomorphisms of vertex superalgebras commute with the operators `v ↦ (-1)^{q|v|} v`. -/
theorem map_signTwist (f : VertexAlgHom K V W) (q : Parity) (v : V) :
    f (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (f v) := by
  simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, f.map_proj]

variable (K V) in
/-- **The parity automorphism**: the operator `v ↦ (-1)^{q|v|} v` for a parity `q` is a homomorphism of vertex
superalgebras. -/
def signTwistHom (q : Parity) : VertexAlgHom K V V where
  toLinearMap := signTwist q
  map_proj' r v := by
    rw [signTwist_of_homog q (proj_self r v)]
    simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, proj_comp]
    cases r <;> simp
  map_vac' := by rw [signTwist_of_homog q proj_vac, Parity.koszulSign_even_right, one_smul]
  map_T' v := by simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, proj_T]
  map_prod' n u v := by
    have h : ∀ r, signTwist (𝕜 := K) q (prod (𝕜 := K) n (proj (𝕜 := K) r u) v) =
        prod (𝕜 := K) n (signTwist (𝕜 := K) q (proj (𝕜 := K) r u)) (signTwist (𝕜 := K) q v) := fun r => by
      rw [signTwist_prod q (proj_self r u), signTwist_of_homog q (proj_self r u), map_smul, LinearMap.smul_apply]
    rw [← proj_add (𝕜 := K) u]
    simp only [map_add, LinearMap.add_apply, h]

/-- The value of the parity automorphism. -/
theorem signTwistHom_apply (q : Parity) (v : V) : signTwistHom K V q v = signTwist (𝕜 := K) q v := rfl

end Twist

/-! ### Sign operators -/

/-- **A sign operator** of a module over a vertex superalgebra: a linear map `σ` with `σ² = 1` and
`σ(a₍ₙ₎x) = (-1)^{|a|} a₍ₙ₎σ(x)` for homogeneous `a`. -/
structure ModuleSign {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M) where
  /-- The operator `σ`. -/
  sign : M →ₗ[R] M
  /-- `σ² = 1`. -/
  sign_sign : ∀ x, sign (sign x) = x
  /-- `σ(a₍ₙ₎x) = (-1)^{|a|} a₍ₙ₎σ(x)`. -/
  sign_act : ∀ (n : ℤ) {p : Parity} {a : V}, proj (𝕜 := R) p a = a → ∀ x,
    sign (S.act n a x) = Parity.koszulSign R p Parity.odd • S.act n a (sign x)

namespace ModuleSign

/-! ### Powers and restrictions -/

section General

variable {R V V' M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V'] [AddCommGroup M] [Module R M]
  {S : VertexSuperModule R V M} (σ : ModuleSign S)

/-- The operator `σ^q`, that is, `1` for even and `σ` for odd `q`. -/
def pow : Parity → M →ₗ[R] M
  | .even => LinearMap.id
  | .odd => σ.sign

/-- The commutation relations of the operators `σ^q` with the modes. -/
theorem pow_act (q : Parity) (n : ℤ) {p : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) (x : M) :
    σ.pow q (S.act n a x) = Parity.koszulSign R p q • S.act n a (σ.pow q x) := by
  cases q
  · rw [Parity.koszulSign_even_right, one_smul]; rfl
  · exact σ.sign_act n ha x

/-- The operators `σ^q` commute with the modes of the even elements. -/
theorem pow_act_even (q : Parity) (n : ℤ) {a : V} (ha : proj (𝕜 := R) .even a = a) (x : M) :
    σ.pow q (S.act n a x) = S.act n a (σ.pow q x) := by
  rw [σ.pow_act q n ha, Parity.koszulSign_even_left, one_smul]

/-- `σ^q σ^r = σ^{q+r}`. -/
theorem pow_pow (q r : Parity) (x : M) : σ.pow q (σ.pow r x) = σ.pow (q + r) x := by
  cases q <;> cases r
  · rfl
  · rfl
  · rfl
  · exact σ.sign_sign x

/-- A linear map that intertwines two sign operators intertwines their powers. -/
theorem map_pow {M' : Type*} [AddCommGroup M'] [Module R M'] {S' : VertexSuperModule R V' M'} (σ' : ModuleSign S')
    {f : M →ₗ[R] M'} (hσ : ∀ x, f (σ.sign x) = σ'.sign (f x)) (q : Parity) (x : M) :
    f (σ.pow q x) = σ'.pow q (f x) := by
  cases q
  · rfl
  · exact hσ x

/-- **The restriction of a module along a homomorphism** has the same sign operators. -/
def comap {S : VertexSuperModule R V' M} (σ : ModuleSign S) (f : VertexAlgHom R V V') : ModuleSign (S.comap f) where
  sign := σ.sign
  sign_sign := σ.sign_sign
  sign_act n _ _ ha x := σ.sign_act n ((f.map_proj _ _).symm.trans (congrArg f ha)) x

end General

/-! ### The parity of a vertex superalgebra -/

section Adjoint

variable (K V : Type*) {V' : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup V'] [Module K V'] [VertexSuperAlgebra K V']

/-- **The parity of a vertex superalgebra as a sign operator**: the operator `v ↦ (-1)^{|v|} v` is a sign operator of
the adjoint module. -/
def adjoint : ModuleSign (VertexSuperModule.adjoint K V) where
  sign := signTwist (𝕜 := K) Parity.odd
  sign_sign := signTwist_self Parity.odd
  sign_act n _ _ ha x := (signTwist_prod Parity.odd ha n x).trans (congrArg (· • _) (Parity.koszulSign_comm _ _ _))

variable {K V}

/-- Let `V` act on the vertex superalgebra `V'` through a homomorphism. Then the operator `v ↦ (-1)^{|v|} v` on `V'` is
a sign operator. -/
def ofHom (f : VertexAlgHom K V V') : ModuleSign (VertexSuperModule.ofHom f) := (adjoint K V').comap f

/-- The operators `σ^q` for the parity of a vertex superalgebra are the operators `v ↦ (-1)^{q|v|} v`. -/
theorem adjoint_pow (q : Parity) (v : V) : (adjoint K V).pow q v = signTwist (𝕜 := K) q v := by
  cases q with
  | even => rw [signTwist_even]; rfl
  | odd => rfl

end Adjoint

/-! ### Modules over the algebra of a list of operator products -/

section Generators

open LinearOPE

variable {K G M : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} [AddCommGroup M] [Module K M]

/-- **Sign operators can be checked on the generators.** Let `S` be a module over `Voa D`, and let `s` be a linear map
with `s² = 1` and `s(a₍ₙ₎x) = (-1)^{|a|} a₍ₙ₎s(x)` for all generators `a`. Then the same formula holds for all
homogeneous elements of `Voa D`, so `s` is a sign operator. -/
def ofGen (S : VertexSuperModule K D.Voa M) (s : M →ₗ[K] M) (h₁ : ∀ x, s (s x) = x)
    (h₂ : ∀ a (n : ℤ) x, s (S.act n (Voa.gen D a) x) =
      Parity.koszulSign K (D.par a) Parity.odd • S.act n (Voa.gen D a) (s x)) : ModuleSign S where
  sign := s
  sign_sign := h₁
  sign_act {n p u} hu x := by
    -- `s` is a homomorphism to the module that is twisted by the parity automorphism
    have h : s (S.act n u x) = S.act n (signTwist (𝕜 := K) Parity.odd u) (s x) :=
      VertexSuperModule.map_act_of_gen (S' := S.comap (signTwistHom K D.Voa Parity.odd)) (N := ⊤)
        (fun _ _ _ _ => trivial) (fun a n x _ => by
          rw [h₂, VertexSuperModule.comap_act, signTwistHom_apply, signTwist_of_homog _ (Voa.gen_homog D a), map_smul,
            LinearMap.smul_apply, Parity.koszulSign_comm]) u n trivial
    rw [h, signTwist_of_homog _ hu, map_smul, LinearMap.smul_apply, Parity.koszulSign_comm]

end Generators

end ModuleSign

/-! ### Subspaces -/

/-- **The restriction of a sign operator** to a subspace that is stable under the modes and under the sign. -/
def ModuleSign.restrict {K V M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] [AddCommGroup M] [Module K M] {S : VertexSuperModule K V M} (σ : ModuleSign S)
    {N : Submodule K M} (hN : ∀ (n : ℤ) (a : V), ∀ x ∈ N, S.act n a x ∈ N) (hσ : ∀ x ∈ N, σ.sign x ∈ N) :
    ModuleSign (S.ofSubmodule hN) where
  sign := σ.sign.restrict hσ
  sign_sign x := Subtype.ext (σ.sign_sign x.1)
  sign_act n _ _ ha x := Subtype.ext (σ.sign_act n ha x.1)

end VertexAlgebraTools
