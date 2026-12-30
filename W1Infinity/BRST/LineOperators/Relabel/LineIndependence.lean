module

public import W1Infinity.BRST.LineOperators.Relabel.HookLineRelabel
public import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
public import W1Infinity.BRST.LineOperators.Relabel.RepresentationChange
public import VertexAlgebraTools.MultiplicitySpaces.HomSpaceMaps

import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# The line spaces depend only on the numbers of the indices and on the Young diagrams

The line space `matterLine Ψ ρ σ` for `N = M`, and the line space `hookLine q Ψ ρ σ` for `N = M + n`, `n ≥ 1`, are
defined with a set `I` of indices with parities `p`, and with representations `ρ` and `σ` that are given by the action
of the matrix units on a basis. This file shows that up to isomorphism the line spaces do not depend on these choices.

* `matterLineCongr`, `Hook.hookLineCongr`: let `e : I' ≃ I` be a bijection that respects the parities, and let `ρ'`,
  `σ'` be representations for the set `I'` that are isomorphic to `ρ`, `σ` under this bijection. The isomorphisms of the
  representations are linear bijections that commute with the matrix units. They may change the parities. Then the line
  spaces are isomorphic. For finite bases of `σ` and `σ'` the isomorphism is linear over every even vertex algebra whose
  homomorphisms to the two cosets correspond to each other (`isHom_matterLineCongr`, `Hook.isHom_hookLineCongr`).
* `exists_matterLine_equiv`, `Hook.exists_hookLine_equiv`: **the line space is determined up to isomorphism by the
  numbers `M` and `L` of the even and odd indices, by `n` and the column `q`, and by the Young diagrams `l` and `m`.**
  Let `ρ` and `ρ'` be representations of the contravariant type `l`, and `σ` and `σ'` representations of the
  contravariant type `m`, for two sets of indices with the same numbers of even and odd indices. Then the line spaces
  are isomorphic as modules over `W_{1+∞}`. The algebra acts through the homomorphisms to the cosets that map `J`, `T`,
  `V` to the explicit fields.
* `matterLine_change_indices`, `Hook.hookLine_change_indices`: so a statement on the line spaces as modules over
  `W_{1+∞}` can be proved with any set of indices that has the right numbers of even and odd elements. For a given line
  space these theorems provide the representations and the homomorphism from `W_{1+∞}` for the other set of indices, and
  the isomorphism.

The isomorphisms exist for every number `Ψ`. The existence of the homomorphisms from `W_{1+∞}` to the cosets that map
`J`, `T`, `V` to the explicit fields is an assumption here. For irrational `Ψ` it is proved in `exists_cosetHom_ker` and
`Hook.exists_hookHom`. (For `Ψ = 0, 1` the formulas for the explicit fields contain a division by zero.)

*Proof.* The isomorphism is the composition of the isomorphisms for a change of the first representation
(`RepresentationChange`), of the second representation (`VertexAlgebraTools.MultiplicitySpaces.HomSpaceMaps`), and of
the set of indices (`MatterRelabel`, `HookLineRelabel`). Two representations of the same contravariant type are
isomorphic up to a change of the parities (`GlRep.IsContravariant.exists_equivalent`), and the type does not depend on
the names of the indices (`GlRep.isContravariant_relabel`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf

/-! ### The case `N = M` -/

section Matter

variable {K : Type*} [Field K] [Algebra ℚ K] {I I' J J' J₁ J₁' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {p : I → Parity} {p' : I' → Parity} (Ψ : K) {ρ : GlRep K p J} {σ : GlRep K p J₁} {ρ' : GlRep K p' J'}
  {σ' : GlRep K p' J₁'} (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (g : (J' →₀ K) ≃ₗ[K] (J →₀ K))
  (hg : ∀ x v, g (ρ'.op x v) = ρ.op (e x.1, e x.2) (g v)) (h : (J₁' →₀ K) ≃ₗ[K] (J₁ →₀ K))
  (hh : ∀ x v, h (σ'.op x v) = σ.op (e x.1, e x.2) (h v))

/-- **The isomorphism of the line spaces for `N = M`** that belongs to a bijection `e : I' ≃ I` of the indices and to
isomorphisms `g : ρ' → ρ` and `h : σ' → σ` of the representations: linear bijections that map the action of the matrix
unit `E_ab` to the action of `E_{e(a) e(b)}`. -/
def matterLineCongr : matterLine Ψ ρ' σ' ≃ₗ[K] matterLine Ψ ρ σ :=
  (matterLineChange Ψ (ρ₁ := ρ.relabel e hp) g hg σ').trans
    ((homPullEquiv (σ' := σ.relabel e hp) (matterExtCurrents Ψ (ρ.relabel e hp)) (matterModule Ψ (ρ.relabel e hp)) h
      hh).symm.trans (matterLineRelabel e hp Ψ ρ σ))

variable {Ψ} [Finite J₁] [Finite J₁']

/-- **The isomorphism of the line spaces is a homomorphism of modules** over every even vertex algebra `C` with
homomorphisms `f'` and `f` to the two cosets that correspond to each other, if `σ` and `σ'` have finite bases. -/
theorem isHom_matterLineCongr {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f' : VertexAlgHom K C (cornerCoset p' Ψ).carrier) (f : VertexAlgHom K C (cornerCoset p Ψ).carrier)
    (hf : ∀ c, matterRelabel e hp Ψ (f' c).1 = (f c).1) :
    letI := matterLineAct ρ' σ' f'; letI := matterLineAct ρ σ f
    VertexModule.IsHom K C (matterLineCongr Ψ e hp g hg h hh).toLinearMap := by
  let := matterLineAct ρ' σ' f'
  let := matterLineAct (ρ.relabel e hp) σ' f'
  let := matterLineAct (ρ.relabel e hp) (σ.relabel e hp) f'
  let := matterLineAct ρ σ f
  have h1 := isHom_matterLineChange (ρ₁ := ρ.relabel e hp) g hg σ' f'
  have h2 : VertexModule.IsHom K C (homPullEquiv (σ' := σ.relabel e hp) (matterExtCurrents Ψ (ρ.relabel e hp))
      (matterModule Ψ (ρ.relabel e hp)) h hh).toLinearMap := isHom_homPullEquiv _ _ _ h hh
  exact (isHom_matterLineRelabel e hp ρ σ f' f hf).comp (h2.symm.comp h1)

/-- **The line space for `N = M` depends only on `M`, `L`, `l` and `m`.** Consider two sets of indices with the same
numbers of even and odd indices, representations `ρ`, `ρ'` of the contravariant type `l`, and representations `σ`, `σ'`
of the contravariant type `m`, where `σ` and `σ'` have finite bases. Then the line spaces are isomorphic as modules over
`W_{1+∞}`, which acts through the homomorphisms to the cosets that map `J`, `T`, `V` to the explicit fields. -/
theorem exists_matterLine_equiv (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p) {l m : YoungDiagram}
    (hρ' : ρ'.IsContravariant l) (hρ : ρ.IsContravariant l) (hσ' : σ'.IsContravariant m) (hσ : σ.IsContravariant m)
    {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p' Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier} (hφ' : IsCosetHom φ') (hφ : IsCosetHom φ) :
    letI := matterLineAct ρ' σ' φ'; letI := matterLineAct ρ σ φ
    ∃ E : matterLine Ψ ρ' σ' ≃ₗ[K] matterLine Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨_, g, hg⟩ := hρ'.exists_equivalent (hρ.relabel e hp)
  obtain ⟨_, h, hh⟩ := hσ'.exists_equivalent (hσ.relabel e hp)
  exact ⟨matterLineCongr Ψ e hp g hg.map_op h hh.map_op,
    isHom_matterLineCongr e hp g hg.map_op h hh.map_op φ' φ (hφ'.relabel e hp hφ)⟩

omit [Finite J₁'] in
/-- **The line space for `N = M` can be studied with any set of indices.** Let `ρ` and `σ` be representations of the
contravariant types `l` and `m` for a set `I` of indices, where `σ` has a finite basis, and let `I'` be a set with the
same numbers of even and odd indices. Then there are representations `ρ'`, `σ'` of the same types for the set `I'`, and
a homomorphism `φ'` from `W_{1+∞}` to the coset for `I'` that maps `J`, `T`, `V` to the explicit fields, such that the
line spaces are isomorphic as modules over `W_{1+∞}`. -/
theorem matterLine_change_indices (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p)
    {l m : YoungDiagram} (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier} (hφ : IsCosetHom φ) :
    ∃ (ρ' : GlRep K p' J) (σ' : GlRep K p' J₁) (φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p' Ψ).carrier),
      ρ'.IsContravariant l ∧ σ'.IsContravariant m ∧ IsCosetHom φ' ∧
        letI := matterLineAct ρ' σ' φ'; letI := matterLineAct ρ σ φ
        ∃ E : matterLine Ψ ρ' σ' ≃ₗ[K] matterLine Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨φ', hφ'⟩ := hφ.exists_relabel e hp
  exact ⟨ρ.relabel e hp, σ.relabel e hp, φ', hρ.relabel e hp, hσ.relabel e hp, hφ', matterLineRelabel e hp Ψ ρ σ,
    isHom_matterLineRelabel_cosetHom e hp ρ σ hφ' hφ⟩

end Matter

/-! ### The case `N = M + n` -/

namespace Hook

section Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I' J J' J₁ J₁' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {n : ℕ} {p : I → Parity} {p' : I' → Parity} (q : Fin n) (Ψ : K)
  {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J₁} {ρ' : GlRep K (rowParity (n := n) p') J'}
  {σ' : GlRep K p' J₁'} (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (g : (J' →₀ K) ≃ₗ[K] (J →₀ K))
  (hg : ∀ x v, g (ρ'.op x v) = ρ.op (rowCongr n e x.1, rowCongr n e x.2) (g v)) (h : (J₁' →₀ K) ≃ₗ[K] (J₁ →₀ K))
  (hh : ∀ x v, h (σ'.op x v) = σ.op (e x.1, e x.2) (h v))

/-- **The isomorphism of the line spaces for `N = M + n`** that belongs to a bijection `e : I' ≃ I` of the indices and
to isomorphisms `g : ρ' → ρ` and `h : σ' → σ` of the representations: linear bijections that map the action of a matrix
unit to the action of the matrix unit with the corresponding rows. -/
def hookLineCongr : hookLine q Ψ ρ' σ' ≃ₗ[K] hookLine q Ψ ρ σ :=
  (hookLineChange q Ψ (ρ₁ := relabelRow ρ e hp) g hg σ').trans
    ((homPullEquiv (σ' := σ.relabel e hp) (hookExtCurrents q Ψ (relabelRow ρ e hp)) (closedWeyl q Ψ (relabelRow ρ e hp))
      h hh).symm.trans (hookLineRelabel q e hp Ψ ρ σ))

variable {q Ψ} [Finite J₁] [Finite J₁']

/-- **The isomorphism of the line spaces is a homomorphism of modules** over every even vertex algebra `C` with
homomorphisms `f'` and `f` to the two cosets that correspond to each other, if `σ` and `σ'` have finite bases. -/
theorem isHom_hookLineCongr {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f' : VertexAlgHom K C (hookCoset p' q Ψ).carrier) (f : VertexAlgHom K C (hookCoset p q Ψ).carrier)
    (hf : ∀ c, negRelabel q e hp Ψ (f' c).1 = (f c).1) :
    letI := hookLineAct ρ' f' σ'; letI := hookLineAct ρ f σ
    VertexModule.IsHom K C (hookLineCongr q Ψ e hp g hg h hh).toLinearMap := by
  let := hookLineAct ρ' f' σ'
  let := hookLineAct (relabelRow ρ e hp) f' σ'
  let := hookLineAct (relabelRow ρ e hp) f' (σ.relabel e hp)
  let := hookLineAct ρ f σ
  have h1 := isHom_hookLineChange (ρ₁ := relabelRow ρ e hp) g hg σ' f'
  have h2 : VertexModule.IsHom K C (homPullEquiv (σ' := σ.relabel e hp) (hookExtCurrents q Ψ (relabelRow ρ e hp))
      (closedWeyl q Ψ (relabelRow ρ e hp)) h hh).toLinearMap := isHom_homPullEquiv _ _ _ h hh
  exact (isHom_hookLineRelabel e hp ρ σ f' f hf).comp (h2.symm.comp h1)

/-- **The line space for `N = M + n` depends only on `M`, `L`, `n`, `q`, `l` and `m`.** Consider two sets of indices
with the same numbers of even and odd indices, representations `ρ`, `ρ'` of `𝔤𝔩(M+n|L)` of the contravariant type `l`,
and representations `σ`, `σ'` of `𝔤𝔩(M|L)` of the contravariant type `m`, where `σ` and `σ'` have finite bases. Then the
line spaces are isomorphic as modules over `W_{1+∞}`, which acts through the homomorphisms to the cosets that map `J`,
`T`, `V` to the explicit fields. -/
theorem exists_hookLine_equiv (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p) {l m : YoungDiagram}
    (hρ' : ρ'.IsContravariant l) (hρ : ρ.IsContravariant l) (hσ' : σ'.IsContravariant m) (hσ : σ.IsContravariant m)
    {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := hookLineAct ρ' φ' σ'; letI := hookLineAct ρ φ σ
    ∃ E : hookLine q Ψ ρ' σ' ≃ₗ[K] hookLine q Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨_, g, hg⟩ := hρ'.exists_equivalent (hρ.relabel (rowCongr n e) (rowParity_rowCongr e hp))
  obtain ⟨_, h, hh⟩ := hσ'.exists_equivalent (hσ.relabel e hp)
  exact ⟨hookLineCongr q Ψ e hp g hg.map_op h hh.map_op,
    isHom_hookLineCongr e hp g hg.map_op h hh.map_op φ' φ (negRelabel_hookHom e hp hφ' hφ)⟩

omit [Finite J₁'] in
/-- **The line space for `N = M + n` can be studied with any set of indices.** Let `ρ` and `σ` be representations of the
contravariant types `l` and `m` for a set `I` of indices, where `σ` has a finite basis, and let `I'` be a set with the
same numbers of even and odd indices. Then there are representations `ρ'`, `σ'` of the same types for the set `I'`, and
a homomorphism `φ'` from `W_{1+∞}` to the coset for `I'` that maps `J`, `T`, `V` to the explicit fields, such that the
line spaces are isomorphic as modules over `W_{1+∞}`. -/
theorem hookLine_change_indices (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p)
    {l m : YoungDiagram} (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    ∃ (ρ' : GlRep K (rowParity (n := n) p') J) (σ' : GlRep K p' J₁)
      (φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier),
      ρ'.IsContravariant l ∧ σ'.IsContravariant m ∧
        (∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i) ∧
          letI := hookLineAct ρ' φ' σ'; letI := hookLineAct ρ φ σ
          ∃ E : hookLine q Ψ ρ' σ' ≃ₗ[K] hookLine q Ψ ρ σ,
            VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨φ', hφ'⟩ := exists_hookHom_relabel e hp hφ
  exact ⟨relabelRow ρ e hp, σ.relabel e hp, φ', hρ.relabel _ _, hσ.relabel e hp, hφ', hookLineRelabel q e hp Ψ ρ σ,
    isHom_hookLineRelabel_hookHom e hp ρ σ hφ' hφ⟩

end Hook

end Hook

end W1Infinity.BRST
