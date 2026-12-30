module

public import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces
public import VertexAlgebraTools.Representations.Reindexing

/-!
# The line spaces for `N = M + n` with other names for the indices

Let `e : I' ≃ I` be a bijection of two finite sets of indices that respects the parities, let `n ≥ 1`, and let `ρ` be a
representation of `𝔤𝔩(M+n|L)`, where the rows are the `n` rows of the block and the rows of `I`. The bijection defines
the representation `relabelRow ρ e hp` for the rows of the block and the rows of `I'`. In this file the isomorphisms of
`HookRelabel` are extended to the algebras with the basis vectors of `ρ` as additional letters. All statements hold for
every number `Ψ`.

* `negExtRelabel q e hp Ψ ρ`: **the isomorphism of the affine algebras of `𝔭` with letters**. It maps the letters to the
  letters and extends the isomorphism without letters. `complexExtRelabel q e hp Ψ ρ` is the isomorphism of the BRST
  complexes with letters. It commutes with the BRST operators and with the homomorphisms from the affine algebras of `𝔭`
  (`complexExtRelabel_complexExtQ`, `complexExtRelabel_toComplexExt`).
* `negExtRelabel_mem_closedWeyl_iff`: **the isomorphism maps the closed vectors of the Weyl module onto the closed
  vectors of the Weyl module.**
* `hookLineRelabel q e hp Ψ ρ σ`: **the isomorphism of the line spaces** from the labels with the names in `I'` to the
  labels `ρ`, `σ`. If the basis of `σ` is finite, it is an isomorphism of modules over every even vertex algebra with
  homomorphisms to the two cosets that correspond to each other (`isHom_hookLineRelabel`).
* `isHom_hookLineRelabel_hookHom`: for a finite basis of `σ` the isomorphism of the line spaces is linear over
  `W_{1+∞}`, which acts through the homomorphisms to the two cosets that map `J`, `T`, `V` to the explicit fields.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {I I' J J' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {n : ℕ} {p : I → Parity} {p' : I' → Parity} (q : Fin n) (e : I' ≃ I) (hp : ∀ a, p' a = p (e a))
  (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The representation of `𝔤𝔩(M+n|L)` with other names for the indices**: the rows of the block are fixed. -/
abbrev relabelRow (ρ : GlRep K (rowParity (n := n) p) J) (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) :
    GlRep K (rowParity (n := n) p') J := ρ.relabel (rowCongr n e) (rowParity_rowCongr e hp)

/-! ### The algebras with letters -/

section Letters

omit [Algebra ℚ K] in
/-- The hatted currents of `𝔭` with the letters of a representation have the same operator products for the two sets of
indices. -/
theorem isReindexing_negRep : IsReindexing ((negOPE p' q Ψ).extend (negRep q Ψ (relabelRow ρ e hp)))
    ((negOPE p q Ψ).extend (negRep q Ψ ρ)) ((negCongr q e).sumCongr (Equiv.refl J)) :=
  (isReindexing_negOPE q e hp Ψ).extend (fun _ => rfl) fun _ _ => rfl

omit [Algebra ℚ K] in
private theorem complexRep_act (x : (Row n I' × Row n I') ⊕ (Pos I' q ⊕ Pos I' q)) (j : J) :
    (complexRep q Ψ (relabelRow ρ e hp)).act x j = (complexRep q Ψ ρ).act
      ((((rowCongr n e).prodCongr (rowCongr n e)).sumCongr ((posCongr q e).sumCongr (posCongr q e))) x) j := by
  rcases x with x | x <;> rfl

omit [Algebra ℚ K] in
/-- The generators of the BRST complex with the letters of a representation have the same operator products for the two
sets of indices. -/
theorem isReindexing_complexRep : IsReindexing ((complexOPE p' q Ψ).extend (complexRep q Ψ (relabelRow ρ e hp)))
    ((complexOPE p q Ψ).extend (complexRep q Ψ ρ))
      ((((rowCongr n e).prodCongr (rowCongr n e)).sumCongr ((posCongr q e).sumCongr (posCongr q e))).sumCongr
        (Equiv.refl J)) :=
  (isReindexing_complexOPE q e hp Ψ).extend (fun _ => rfl) (complexRep_act q e hp Ψ ρ)

/-- **The isomorphism of the affine algebras of `𝔭` with letters.** It maps the letters to the letters. -/
def negExtRelabel : VertexAlgHom K (NegExt q Ψ (relabelRow ρ e hp)) (NegExt q Ψ ρ) :=
  (isReindexing_negRep q e hp Ψ ρ).hom

/-- **The isomorphism of the BRST complexes with letters.** It maps the letters to the letters. -/
def complexExtRelabel : VertexAlgHom K (ComplexExt q Ψ (relabelRow ρ e hp)) (ComplexExt q Ψ ρ) :=
  (isReindexing_complexRep q e hp Ψ ρ).hom

/-- The homomorphism of the affine algebras of `𝔭` with letters is bijective. -/
theorem negExtRelabel_bijective : Function.Bijective (negExtRelabel q e hp Ψ ρ) :=
  (isReindexing_negRep q e hp Ψ ρ).hom_bijective

/-- The homomorphism of the complexes with letters is bijective. -/
theorem complexExtRelabel_bijective : Function.Bijective (complexExtRelabel q e hp Ψ ρ) :=
  (isReindexing_complexRep q e hp Ψ ρ).hom_bijective

/-- The isomorphism with letters extends the isomorphism without letters. -/
theorem negExtRelabel_negIncl (u : NegAlgebra p' q Ψ) :
    negExtRelabel q e hp Ψ ρ (negIncl q Ψ (relabelRow ρ e hp) u) = negIncl q Ψ ρ (negRelabel q e hp Ψ u) :=
  (isReindexing_negOPE q e hp Ψ).hom_extendHom (fun _ => rfl) (fun _ _ => rfl) u

/-- **The images of the letters** are the letters. -/
theorem negExtRelabel_letter (v : J →₀ K) : negExtRelabel q e hp Ψ ρ (letterMap (negRep q Ψ (relabelRow ρ e hp)) v) =
    letterMap (negRep q Ψ ρ) v :=
  (isReindexing_negOPE q e hp Ψ).hom_letterMap (fun _ => rfl) (fun _ _ => rfl) v

/-- The images of the currents of `𝔤𝔩(M|L)` in the algebra with letters are the currents of the corresponding matrix
units. -/
theorem negExtRelabel_currents (x : I' × I') :
    negExtRelabel q e hp Ψ ρ ((hookExtCurrents q Ψ (relabelRow ρ e hp)).X x) =
      (hookExtCurrents q Ψ ρ).X (e x.1, e x.2) :=
  (negExtRelabel_negIncl q e hp Ψ ρ _).trans (congrArg _ (negRelabel_innerCurr q e hp Ψ x))

/-- The isomorphism of the complexes with letters extends the isomorphism without letters. -/
theorem complexExtRelabel_complexIncl (u : HookComplex p' q Ψ) :
    complexExtRelabel q e hp Ψ ρ (complexIncl q Ψ (relabelRow ρ e hp) u) =
      complexIncl q Ψ ρ (hookRelabel q e hp Ψ u) := by
  obtain ⟨v, rfl⟩ := (complexHom_bijective p' q Ψ).2 u
  -- on the vertex superalgebra of the generators the homomorphism `complexIncl` is the inclusion `extendHom`
  have h1 : complexIncl q Ψ (relabelRow ρ e hp) (complexHom p' q Ψ v) = extendHom _ v :=
    congrArg (extendHom _) (VertexAlgebraTools.inverseHom_apply _ _ v)
  have h2 : ∀ w, complexIncl q Ψ ρ (complexHom p q Ψ w) = extendHom _ w := fun w =>
    congrArg (extendHom _) (VertexAlgebraTools.inverseHom_apply _ _ w)
  have h3 : hookRelabel q e hp Ψ (complexHom p' q Ψ v) =
      complexHom p q Ψ ((isReindexing_complexOPE q e hp Ψ).hom v) := IsReindexing.superTensorHom_toTensor _ _ v
  rw [h1, h3, h2]
  exact (isReindexing_complexOPE q e hp Ψ).hom_extendHom (fun _ => rfl) (complexRep_act q e hp Ψ ρ) v

/-- **The isomorphism of the complexes with letters commutes with the BRST operators.** -/
theorem complexExtRelabel_complexExtQ (v : ComplexExt q Ψ (relabelRow ρ e hp)) :
    complexExtRelabel q e hp Ψ ρ (complexExtQ q Ψ (relabelRow ρ e hp) v) =
      complexExtQ q Ψ ρ (complexExtRelabel q e hp Ψ ρ v) := by
  rw [complexExtQ, VertexAlgHom.map_prod, complexExtRelabel_complexIncl, hookRelabel_q]
  rfl

/-- The homomorphisms from the affine algebras of `𝔭` to the complexes, with letters, correspond to each other. -/
theorem complexExtRelabel_toComplexExt (v : NegExt q Ψ (relabelRow ρ e hp)) :
    complexExtRelabel q e hp Ψ ρ (toComplexExt q Ψ (relabelRow ρ e hp) v) =
      toComplexExt q Ψ ρ (negExtRelabel q e hp Ψ ρ v) := by
  have h : (complexExtRelabel q e hp Ψ ρ).comp (toComplexExt q Ψ (relabelRow ρ e hp)) =
      (toComplexExt q Ψ ρ).comp (negExtRelabel q e hp Ψ ρ) := Voa.hom_ext fun x => by
    change complexExtRelabel q e hp Ψ ρ (toComplexExt q Ψ (relabelRow ρ e hp) (Voa.gen _ x)) =
      toComplexExt q Ψ ρ (negExtRelabel q e hp Ψ ρ (Voa.gen _ x))
    rcases x with x | j
    · have h1 := toComplexExt_negIncl q Ψ (relabelRow ρ e hp) (Voa.gen _ x)
      have h2 := toComplexExt_negIncl q Ψ ρ (negRelabel q e hp Ψ (Voa.gen _ x))
      rw [negIncl, extendHom_gen] at h1
      rw [← negExtRelabel_negIncl, negIncl, extendHom_gen] at h2
      rw [h1, h2, complexExtRelabel_complexIncl, hookRelabel_toComplex]
    · rw [toComplexExt, toComplexExt, HasOPE.lift_gen, negExtRelabel, IsReindexing.hom_gen]
      exact ((isReindexing_complexRep q e hp Ψ ρ).hom_gen (.inr j)).trans
        ((toComplexExt_hasOPE q Ψ ρ).lift_gen (.inr j)).symm
  exact DFunLike.congr_fun h v

/-- **The isomorphism maps the closed vectors of the Weyl module onto the closed vectors of the Weyl module.** -/
theorem negExtRelabel_mem_closedWeyl_iff {v : NegExt q Ψ (relabelRow ρ e hp)} :
    negExtRelabel q e hp Ψ ρ v ∈ closedWeyl q Ψ ρ ↔ v ∈ closedWeyl q Ψ (relabelRow ρ e hp) := by
  refine and_congr ((isReindexing_negOPE q e hp Ψ).hom_mem_weyl_iff (fun _ => rfl) fun _ _ => rfl) ?_
  change complexExtQ q Ψ ρ (toComplexExt q Ψ ρ (negExtRelabel q e hp Ψ ρ v)) = 0 ↔
    complexExtQ q Ψ (relabelRow ρ e hp) (toComplexExt q Ψ (relabelRow ρ e hp) v) = 0
  rw [← complexExtRelabel_toComplexExt, ← complexExtRelabel_complexExtQ]
  exact (injective_iff_map_eq_zero' _).mp (complexExtRelabel_bijective q e hp Ψ ρ).1 _

end Letters

/-! ### The line spaces -/

section Line

variable (σ : GlRep K p J')

/-- **The isomorphism of the line spaces for `N = M + n`** that belongs to a bijection of the indices. It is given by
the isomorphism `negExtRelabel` on the vectors of a homomorphism. -/
def hookLineRelabel : hookLine q Ψ (relabelRow ρ e hp) (σ.relabel e hp) ≃ₗ[K] hookLine q Ψ ρ σ :=
  homTransportEquiv e (negExtRelabel q e hp Ψ ρ).toLinearMap
    (fun _ => (negExtRelabel_mem_closedWeyl_iff q e hp Ψ ρ).mpr)
    (fun x n v _ => ((negExtRelabel q e hp Ψ ρ).map_prod _ _ v).trans (by rw [negExtRelabel_currents]; rfl))
    (fun _ _ => rfl) (fun _ _ => (injective_iff_map_eq_zero _).mp (negExtRelabel_bijective q e hp Ψ ρ).1 _)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := (negExtRelabel_bijective q e hp Ψ ρ).2 w
      exact ⟨v, (negExtRelabel_mem_closedWeyl_iff q e hp Ψ ρ).mp hw, rfl⟩)
    fun x => negIncl_mem_stab q Ψ (relabelRow ρ e hp) (innerCurr_mem p' q Ψ x)

/-- The image of a homomorphism `Φ` consists of the images of the vectors `Φ_j`. -/
theorem hookLineRelabel_apply (Φ : hookLine q Ψ (relabelRow ρ e hp) (σ.relabel e hp)) (j : J') :
    (hookLineRelabel q e hp Ψ ρ σ Φ).1 j = negExtRelabel q e hp Ψ ρ (Φ.1 j) := rfl

variable {q Ψ} [Finite J']

/-- **The isomorphism of the line spaces is a homomorphism of modules** over every even vertex algebra `C` with
homomorphisms `f'` and `f` to the two cosets that correspond to each other, if the basis of `σ` is finite. -/
theorem isHom_hookLineRelabel {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f' : VertexAlgHom K C (hookCoset p' q Ψ).carrier) (f : VertexAlgHom K C (hookCoset p q Ψ).carrier)
    (hf : ∀ c, negRelabel q e hp Ψ (f' c).1 = (f c).1) :
    letI := hookLineAct (relabelRow ρ e hp) f' (σ.relabel e hp); letI := hookLineAct ρ f σ
    VertexModule.IsHom K C (hookLineRelabel q e hp Ψ ρ σ).toLinearMap := fun m c Φ =>
  Subtype.ext (funext fun j => ((negExtRelabel q e hp Ψ ρ).map_prod m _ (Φ.1 j)).trans
    (congrArg (fun a => prod (𝕜 := K) m a _) ((negExtRelabel_negIncl q e hp Ψ ρ _).trans (congrArg _ (hf c)))))

/-- **The isomorphism of the line spaces is an isomorphism of modules over `W_{1+∞}`.** The algebra acts through the
homomorphisms to the cosets that map `J`, `T`, `V` to the explicit fields. Here the basis of `σ` is finite. -/
theorem isHom_hookLineRelabel_hookHom {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (h' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (h : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := hookLineAct (relabelRow ρ e hp) φ' (σ.relabel e hp); letI := hookLineAct ρ φ σ
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) (hookLineRelabel q e hp Ψ ρ σ).toLinearMap :=
  isHom_hookLineRelabel e hp ρ σ φ' φ (negRelabel_hookHom e hp h' h)

end Line

end W1Infinity.BRST.Hook
