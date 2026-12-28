module

public import W1Infinity.BRST.LineOperators.Relabel.LineIndependence
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLift
public import W1Infinity.BRST.SpectralFlow.Weights.FlowStress

/-!
# The line spaces with a flow depend only on the numbers of the indices and on the Young diagrams

The line space `flowLine q g Ψ ρ σ` of the Drinfeld–Sokolov reduction with a flow `g` is defined with a set `I` of
indices with parities `p`, and with representations `ρ` of `𝔤𝔩(M+n|L)` and `σ` of `𝔤𝔩(M|L)` that are given by the action
of the matrix units on a basis. This file shows that up to isomorphism the line space does not depend on these choices.
For the line spaces without a flow this is done in `LineIndependence`.

* `map_flowAct`: linear maps between the modules `flowAct` for two sets of indices with the same superdimension, where
  the generators of the affine algebras of `𝔭` correspond by an injective map of the rows that preserves parities,
  columns and flows. If such a linear map intertwines the modes of the generators without a flow, then it intertwines
  the modes of all elements for the modules with the flow. This is a case of `LinearOPE.Flow.map_module_act`.
* `flowLineRelabel`: **the isomorphism of the line spaces that belongs to a bijection `e : I' ≃ I` of the indices.**
  `flowLineChange`: the isomorphism that belongs to an isomorphism of the representation `ρ`. For the representation `σ`
  one can use `homPullEquiv`. For finite bases all three are homomorphisms of modules over every even vertex algebra
  that maps to the cosets (`isHom_flowLineRelabel`, `isHom_flowLineChange`, `isHom_homPullEquiv_flowLine`).
* `exists_flowLine_equiv`: **the line space with a flow is determined up to isomorphism by the numbers `M` and `L` of
  the even and odd indices, by `n`, the column `q` and the flow `g`, and by the Young diagrams `l` and `m`** of the
  representations of contravariant type. The isomorphism is linear over `W_{1+∞}`, which acts through the homomorphisms
  to the cosets that map `J`, `T`, `V` to the explicit fields.
* `flowLine_change_indices`: so a statement on the line spaces as modules over `W_{1+∞}` can be proved with any set of
  indices that has the right numbers of even and odd elements.

The isomorphisms exist for every number `Ψ` and for every function `g`, if the bases of `ρ` and `σ` are finite.

*Proof.* The isomorphisms are given by the maps `negExtRelabel` and `negChange` of the affine algebras of `𝔭` with
letters, which are also used without a flow. One has to check two properties. First, the maps preserve the closed
vectors. The corresponding maps of the BRST complexes commute with the BRST operator and with the modes of the ghosts
`c^{i,i+1}`, and the BRST operator with a flow is a combination of these operators. Second, the maps are compatible with
the action of the affine algebra of `𝔭` with a flow. For this it is enough to consider the generators. The current
`Ê_rs` acts by `Ê_rs₍ₘ₊f_r-f_s₎ + κ_r δ_rs δ_{m,0}`. The number `κ_r` depends only on the parity, on the column and on
the flow of the row `r`, and on the superdimension `M - L` (`negFlow_const_eq_rowConst`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf
open Cohomology (VertexSuperModule)

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I' J J' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {n : ℕ} {p : I → Parity} {p' : I' → Parity} (q : Fin n) (g : Fin n → ℕ) (Ψ : K)

/-! ### Maps of the rows -/

section Rows

variable {q g Ψ} {j : Row n I' → Row n I} (hj : Function.Injective j) (h₁ : ∀ r, rowParity p (j r) = rowParity p' r)
  (h₂ : ∀ r, col q (j r) = col q r) (h₃ : ∀ r, rowFlow I g (j r) = rowFlow I' g r) (hd : sdim K p = sdim K p')
include hj h₁ h₂ h₃ hd

/-- **The constants of the flow for two sets of indices.** Let `j` be an injective map of the rows that preserves the
parities, the columns and the flows, and let the superdimensions of the two sets of indices be equal. Then the constants
of `Ê_rs` and of `Ê_{j(r) j(s)}` are equal. -/
private theorem negFlow_const_eq_of_rows {x : Neg I' q} {y : Neg I q} (h : y.1 = (j x.1.1, j x.1.2)) :
    (negFlow p q g Ψ).const y = (negFlow p' q g Ψ).const x := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  obtain ⟨_, hy⟩ := y
  obtain rfl := h
  by_cases hrs : r = s
  · subst hrs
    refine (negFlow_const_eq_rowConst p q g Ψ (j r)).trans (Eq.trans ?_ (negFlow_const_eq_rowConst p' q g Ψ r).symm)
    simp only [rowConst, columnDim, h₁, h₂, h₃, hd]
  · exact (ite_eq_right fun h => hrs (hj h)).trans (ite_eq_right hrs).symm

/-- **Linear maps that are compatible with a map of the rows** are compatible with the flows. Let `j` be an injective
map of the rows that preserves the parities, the columns and the flows, and let the superdimensions of the two sets of
indices be equal. Let `f` be the homomorphism with `f(Ê_rs) = Ê_{j(r) j(s)}`, and let the linear map `θ` intertwine the
modes of these currents. Then it intertwines the modes of `c` and `f(c)` for the modules with the flow, for all `c`. -/
theorem map_flowAct {i : Neg I' q → Neg I q} (hi : ∀ x, (i x).1 = (j x.1.1, j x.1.2))
    {f : VertexAlgHom K (NegAlgebra p' q Ψ) (NegAlgebra p q Ψ)} (hf : ∀ x, f (Voa.gen _ x) = Voa.gen _ (i x))
    {ρ' : GlRep K (rowParity (n := n) p') J'} {ρ : GlRep K (rowParity (n := n) p) J}
    {θ : NegExt q Ψ ρ' →ₗ[K] NegExt q Ψ ρ} (hθ : ∀ x m v, θ (prod (𝕜 := K) m (negIncl q Ψ ρ' (Voa.gen _ x)) v) =
      prod (𝕜 := K) m (negIncl q Ψ ρ (Voa.gen _ (i x))) (θ v)) (m : ℤ) (c : NegAlgebra p' q Ψ) (v : NegExt q Ψ ρ') :
    θ ((flowAct q g Ψ ρ').act m c v) = (flowAct q g Ψ ρ).act m (f c) (θ v) := by
  refine Flow.map_module_act hf (fun x => ?_) (fun x => negFlow_const_eq_of_rows hj h₁ h₂ h₃ hd (hi x)) hθ m c v
  change rowFlow I g (i x).1.1 - rowFlow I g (i x).1.2 = rowFlow I' g x.1.1 - rowFlow I' g x.1.2
  rw [hi, h₃, h₃]

end Rows

/-! ### Linear maps of the complexes -/

/-- **Linear maps that commute with the BRST operator with a flow.** Let `L` be a linear map between two complexes with
letters that commutes with the BRST operators without a flow and with the operators `∑_i c^{i,i+1}₍μ_i₎` for all flows.
Then it commutes with the BRST operators with a flow. -/
private theorem map_flowQ {ρ' : GlRep K (rowParity (n := n) p') J'} {ρ : GlRep K (rowParity (n := n) p) J}
    {L : ComplexExt q Ψ ρ' →ₗ[K] ComplexExt q Ψ ρ} (h₁ : ∀ v, L (complexExtQ q Ψ ρ' v) = complexExtQ q Ψ ρ (L v))
    (h₂ : ∀ g v, L (flowCharacterQ q g Ψ ρ' v) = flowCharacterQ q g Ψ ρ (L v)) (v : ComplexExt q Ψ ρ') :
    L (flowQ q g Ψ ρ' v) = flowQ q g Ψ ρ (L v) := by
  have h3 := h₁ v
  rw [← flowQ_zero, ← flowQ_zero, flowQ, flowQ, LinearMap.add_apply, LinearMap.add_apply, map_add, h₂,
    add_left_inj] at h3
  rw [flowQ, flowQ, LinearMap.add_apply, LinearMap.add_apply, map_add, h₂, h3]

/-! ### Other names for the indices -/

section Relabel

variable (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] in
/-- The bijection of the rows respects the flows of the rows. -/
private theorem rowFlow_rowCongr (r : Row n I') : rowFlow I g (rowCongr n e r) = rowFlow I' g r := by
  rcases r with i | a <;> rfl

/-- The isomorphism of the complexes with letters commutes with the operators `∑_i c^{i,i+1}₍μ_i₎`. -/
private theorem complexExtRelabel_flowCharacterQ (v : ComplexExt q Ψ (relabelRow ρ e hp)) :
    complexExtRelabel q e hp Ψ ρ (flowCharacterQ q g Ψ (relabelRow ρ e hp) v) =
      flowCharacterQ q g Ψ ρ (complexExtRelabel q e hp Ψ ρ v) := by
  rw [flowCharacterQ, flowCharacterQ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← (posCongr q e).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : character K (posCongr q e a).1 = character K a.1 := by obtain ⟨⟨i | b, j | c⟩, h⟩ := a <;> rfl
  have h2 : ghostShift g (posCongr q e a) = ghostShift g a :=
    congrArg₂ (· - ·) (rowFlow_rowCongr g e a.1.2) (rowFlow_rowCongr g e a.1.1)
  have h3 : hookRelabel q e hp Ψ ((hookGhosts p' q Ψ).c a) = (hookGhosts p q Ψ).c (posCongr q e a) :=
    hookRelabel_ghost q e hp Ψ (.inl a)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, VertexAlgHom.map_prod, complexExtRelabel_complexIncl, h1,
    h2, h3]

/-- **The isomorphism of the complexes with letters commutes with the BRST operators with a flow.** -/
private theorem complexExtRelabel_flowQ (v : ComplexExt q Ψ (relabelRow ρ e hp)) :
    complexExtRelabel q e hp Ψ ρ (flowQ q g Ψ (relabelRow ρ e hp) v) =
      flowQ q g Ψ ρ (complexExtRelabel q e hp Ψ ρ v) :=
  map_flowQ q g Ψ (L := (complexExtRelabel q e hp Ψ ρ).toLinearMap) (complexExtRelabel_complexExtQ q e hp Ψ ρ)
    (fun g => complexExtRelabel_flowCharacterQ q g Ψ e hp ρ) v

/-- **The isomorphism maps the closed vectors for the reduction with a flow onto the closed vectors for the reduction
with the same flow.** -/
theorem negExtRelabel_mem_closedFlow_iff {v : NegExt q Ψ (relabelRow ρ e hp)} :
    negExtRelabel q e hp Ψ ρ v ∈ closedFlow q g Ψ ρ ↔ v ∈ closedFlow q g Ψ (relabelRow ρ e hp) := by
  refine and_congr ((isReindexing_negOPE q e hp Ψ).hom_mem_weyl_iff (fun _ => rfl) fun _ _ => rfl) ?_
  change flowQ q g Ψ ρ (toComplexExt q Ψ ρ (negExtRelabel q e hp Ψ ρ v)) = 0 ↔
    flowQ q g Ψ (relabelRow ρ e hp) (toComplexExt q Ψ (relabelRow ρ e hp) v) = 0
  rw [← complexExtRelabel_toComplexExt, ← complexExtRelabel_flowQ]
  exact (injective_iff_map_eq_zero' _).mp (complexExtRelabel_bijective q e hp Ψ ρ).1 _

/-- **The isomorphism is compatible with the action of the affine algebra of `𝔭` with a flow.** -/
theorem negExtRelabel_flowAct (m : ℤ) (c : NegAlgebra p' q Ψ) (v : NegExt q Ψ (relabelRow ρ e hp)) :
    negExtRelabel q e hp Ψ ρ ((flowAct q g Ψ (relabelRow ρ e hp)).act m c v) =
      (flowAct q g Ψ ρ).act m (negRelabel q e hp Ψ c) (negExtRelabel q e hp Ψ ρ v) :=
  map_flowAct (i := negCongr q e) (θ := (negExtRelabel q e hp Ψ ρ).toLinearMap) (rowCongr n e).injective
    (fun r => (rowParity_rowCongr e hp r).symm) (col_rowCongr q e) (rowFlow_rowCongr g e)
    (sdim_comp_equiv K e hp).symm (fun _ => rfl) (negRelabel_gen q e hp Ψ)
    (fun x m v => ((negExtRelabel q e hp Ψ ρ).map_prod _ _ v).trans (by
      rw [negExtRelabel_negIncl, negRelabel_gen]; rfl)) m c v

end Relabel

/-! ### Isomorphic representations -/

section Change

variable {J₁ : Type*} {ρ : GlRep K (rowParity (n := n) p) J} {ρ₁ : GlRep K (rowParity (n := n) p) J₁}
  (h : (J →₀ K) →ₗ[K] (J₁ →₀ K)) (hh : ∀ x v, h (ρ.op x v) = ρ₁.op x (h v))

/-- **The map of the complexes** that belongs to a homomorphism of the representations commutes with the BRST operators
with a flow. -/
private theorem complexChange_flowQ (v : ComplexExt q Ψ ρ) :
    complexChange q Ψ h hh (flowQ q g Ψ ρ v) = flowQ q g Ψ ρ₁ (complexChange q Ψ h hh v) := by
  refine map_flowQ q g Ψ (complexChange_complexExtQ q Ψ h hh) (fun g v => ?_) v
  rw [flowCharacterQ, flowCharacterQ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, complexChange_prod]

/-- **The map that belongs to a homomorphism of the representations preserves the closed vectors** for the reduction
with a flow. -/
theorem negChange_mem_closedFlow {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    negChange q Ψ h hh v ∈ closedFlow q g Ψ ρ₁ := by
  obtain ⟨h1, h2⟩ := (mem_closedFlow q g Ψ ρ).mp hv
  refine (mem_closedFlow q g Ψ ρ₁).mpr ⟨letterChange_mem_weyl h _ h1, ?_⟩
  rw [← complexChange_toComplexExt q Ψ h hh h1, ← complexChange_flowQ, h2, map_zero]

/-- **The map that belongs to a homomorphism of the representations is compatible with the action** of the affine
algebra of `𝔭` with a flow. -/
theorem negChange_flowAct (m : ℤ) (c : NegAlgebra p q Ψ) (v : NegExt q Ψ ρ) :
    negChange q Ψ h hh ((flowAct q g Ψ ρ).act m c v) = (flowAct q g Ψ ρ₁).act m c (negChange q Ψ h hh v) :=
  Flow.map_module_act (f := VertexAlgHom.id (𝕜 := K) _) (i := id) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ m v => negChange_prod q Ψ h hh _ m v) m c v

end Change

/-! ### The line spaces -/

section Line

variable {J₁ : Type*} [Finite J]

/-- **Isomorphic representations have isomorphic line spaces with a flow**, if the basis of `ρ` is finite. Let `h` be a
linear bijection from the space of `ρ` to that of `ρ₁` that commutes with the matrix units. It may change parities. -/
def flowLineChange {ρ : GlRep K (rowParity (n := n) p) J} {ρ₁ : GlRep K (rowParity (n := n) p) J₁}
    (h : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hh : ∀ x v, h (ρ.op x v) = ρ₁.op x (h v)) (σ : GlRep K p J') :
    flowLine q g Ψ ρ σ ≃ₗ[K] flowLine q g Ψ ρ₁ σ :=
  homTransportEquiv (Equiv.refl I) (negChange q Ψ h.toLinearMap hh) (fun _ => negChange_mem_closedFlow q g Ψ _ hh)
    (fun _ _ _ _ => negChange_prod q Ψ _ hh _ _ _) (fun _ _ => rfl)
    (fun v hv h0 => by
      rw [← letterChange_letterChange _ (negRep_comm q Ψ h.toLinearMap hh)
        (negRep_comm q Ψ h.symm.toLinearMap (GlRep.symm_op hh)) h.symm_apply_apply hv.1]
      exact (congrArg _ h0).trans (map_zero _))
    (fun w hw => ⟨_, negChange_mem_closedFlow q g Ψ h.symm.toLinearMap (GlRep.symm_op hh) hw,
      letterChange_letterChange _ (negRep_comm q Ψ h.symm.toLinearMap (GlRep.symm_op hh))
        (negRep_comm q Ψ h.toLinearMap hh) h.apply_symm_apply hw.1⟩)
    fun x => hookExtCurrents_mem_stab_closedFlow q Ψ ρ x

variable (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J₁)

/-- **The isomorphism of the line spaces with a flow that belongs to a bijection of the indices**, for `ρ` with a finite
basis. It is given by the isomorphism `negExtRelabel` on the vectors of a homomorphism. -/
def flowLineRelabel : flowLine q g Ψ (relabelRow ρ e hp) (σ.relabel e hp) ≃ₗ[K] flowLine q g Ψ ρ σ :=
  homTransportEquiv e (negExtRelabel q e hp Ψ ρ).toLinearMap
    (fun _ => (negExtRelabel_mem_closedFlow_iff q g Ψ e hp ρ).mpr)
    (fun x m v _ => ((negExtRelabel q e hp Ψ ρ).map_prod _ _ v).trans (by rw [negExtRelabel_currents]; rfl))
    (fun _ _ => rfl) (fun _ _ => (injective_iff_map_eq_zero _).mp (negExtRelabel_bijective q e hp Ψ ρ).1 _)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := (negExtRelabel_bijective q e hp Ψ ρ).2 w
      exact ⟨v, (negExtRelabel_mem_closedFlow_iff q g Ψ e hp ρ).mp hw, rfl⟩)
    fun x => hookExtCurrents_mem_stab_closedFlow q Ψ (relabelRow ρ e hp) x

end Line

/-! ### The action of the cosets -/

section Action

variable {q g Ψ} {J₁ : Type*} [Finite J'] {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

/-- **The isomorphism for isomorphic representations `ρ` and `ρ₁` is a homomorphism of modules** over every even vertex
algebra `C` with a homomorphism to the coset, if `ρ` and `σ` have finite bases. -/
theorem isHom_flowLineChange [Finite J] {ρ : GlRep K (rowParity (n := n) p) J} {ρ₁ : GlRep K (rowParity (n := n) p) J₁}
    (h : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hh : ∀ x v, h (ρ.op x v) = ρ₁.op x (h v)) (σ : GlRep K p J')
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := flowLineAct q g ρ f σ; letI := flowLineAct q g ρ₁ f σ
    VertexModule.IsHom K C (flowLineChange q g Ψ h hh σ).toLinearMap := fun m c Φ =>
  Subtype.ext (funext fun j => negChange_flowAct q g Ψ h.toLinearMap hh m (f c).1 (Φ.1 j))

/-- **The isomorphism for isomorphic representations `σ` and `σ'` is a homomorphism of modules** over every even vertex
algebra `C` with a homomorphism to the coset, if `σ` and `σ'` have finite bases. -/
theorem isHom_homPullEquiv_flowLine [Finite J₁] (ρ : GlRep K (rowParity (n := n) p) J) {σ : GlRep K p J₁}
    {σ' : GlRep K p J'} (k : (J₁ →₀ K) ≃ₗ[K] (J' →₀ K)) (hk : ∀ x v, k (σ.op x v) = σ'.op x (k v))
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := flowLineAct q g ρ f σ'; letI := flowLineAct q g ρ f σ
    VertexModule.IsHom K C (homPullEquiv (hookExtCurrents q Ψ ρ) (closedFlow q g Ψ ρ) k hk).toLinearMap :=
  fun m c Φ => Subtype.ext (funext fun _ => (map_linComb ((flowAct q g Ψ ρ).act m (f c).1) Φ.1 _).symm)

variable (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J')

/-- **The isomorphism for a bijection of the indices is a homomorphism of modules** over every even vertex algebra `C`
with homomorphisms `f'` and `f` to the two cosets that correspond to each other, if `ρ` and `σ` have finite bases. -/
theorem isHom_flowLineRelabel [Finite J] (f' : VertexAlgHom K C (hookCoset p' q Ψ).carrier)
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) (hf : ∀ c, negRelabel q e hp Ψ (f' c).1 = (f c).1) :
    letI := flowLineAct q g (relabelRow ρ e hp) f' (σ.relabel e hp); letI := flowLineAct q g ρ f σ
    VertexModule.IsHom K C (flowLineRelabel q g Ψ e hp ρ σ).toLinearMap := fun m c Φ =>
  Subtype.ext (funext fun j => (negExtRelabel_flowAct q g Ψ e hp ρ m (f' c).1 (Φ.1 j)).trans
    (congrArg (fun u => (flowAct q g Ψ ρ).act m u _) (hf c)))

end Action

/-! ### Independence of the choices -/

section Independence

variable {q g Ψ} {J₁ J₁' : Type*} {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J₁}
  {ρ' : GlRep K (rowParity (n := n) p') J'} {σ' : GlRep K p' J₁'} [Finite J₁]

/-- **The line space with a flow depends only on `M`, `L`, `n`, `q`, the flow, `l` and `m`.** Consider two sets of
indices with the same numbers of even and odd indices, representations `ρ`, `ρ'` of `𝔤𝔩(M+n|L)` of the contravariant
type `l`, and representations `σ`, `σ'` of `𝔤𝔩(M|L)` of the contravariant type `m`, where `σ` and `σ'` have finite
bases. Then the line spaces with the flow `g` are isomorphic as modules over `W_{1+∞}`, which acts through the
homomorphisms to the cosets that map `J`, `T`, `V` to the explicit fields. -/
theorem exists_flowLine_equiv [Finite J₁'] (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p)
    {l m : YoungDiagram} (hρ' : ρ'.IsContravariant l) (hρ : ρ.IsContravariant l) (hσ' : σ'.IsContravariant m)
    (hσ : σ.IsContravariant m) {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ' φ' σ'; letI := flowLineAct q g ρ φ σ
    ∃ E : flowLine q g Ψ ρ' σ' ≃ₗ[K] flowLine q g Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hρ'.finite
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨_, h, hh⟩ := hρ'.exists_equivalent (hρ.relabel (rowCongr n e) (rowParity_rowCongr e hp))
  obtain ⟨_, k, hk⟩ := hσ'.exists_equivalent (hσ.relabel e hp)
  let := flowLineAct q g ρ' φ' σ'
  let := flowLineAct q g (relabelRow ρ e hp) φ' σ'
  let := flowLineAct q g (relabelRow ρ e hp) φ' (σ.relabel e hp)
  let := flowLineAct q g ρ φ σ
  -- first change `ρ'`, then `σ'`, then the names of the indices
  have h2 := isHom_flowLineChange (g := g) (ρ₁ := relabelRow ρ e hp) h hh.map_op σ' φ'
  have h3 := isHom_homPullEquiv_flowLine (g := g) (relabelRow ρ e hp) (σ' := σ.relabel e hp) k hk.map_op φ'
  have h4 := isHom_flowLineRelabel (g := g) e hp ρ σ φ' φ (negRelabel_hookHom e hp hφ' hφ)
  exact ⟨(flowLineChange q g Ψ (ρ₁ := relabelRow ρ e hp) h hh.map_op σ').trans
    ((homPullEquiv (σ' := σ.relabel e hp) (hookExtCurrents q Ψ (relabelRow ρ e hp))
      (closedFlow q g Ψ (relabelRow ρ e hp)) k hk.map_op).symm.trans (flowLineRelabel q g Ψ e hp ρ σ)),
        h4.comp (h3.symm.comp h2)⟩

/-- **The line space with a flow can be studied with any set of indices.** Let `ρ` and `σ` be representations of the
contravariant types `l` and `m` for a set `I` of indices, where `σ` has a finite basis, and let `I'` be a set with the
same numbers of even and odd indices. Then there are representations `ρ'`, `σ'` of the same types for the set `I'`, and
a homomorphism `φ'` from `W_{1+∞}` to the coset for `I'` that maps `J`, `T`, `V` to the explicit fields, such that the
line spaces with the flow `g` are isomorphic as modules over `W_{1+∞}`. -/
theorem flowLine_change_indices (h0 : evenCount p' = evenCount p) (h1 : oddCount p' = oddCount p)
    {l m : YoungDiagram} (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    ∃ (ρ' : GlRep K (rowParity (n := n) p') J) (σ' : GlRep K p' J₁)
      (φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier),
      ρ'.IsContravariant l ∧ σ'.IsContravariant m ∧
        (∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i) ∧
          letI := flowLineAct q g ρ' φ' σ'; letI := flowLineAct q g ρ φ σ
          ∃ E : flowLine q g Ψ ρ' σ' ≃ₗ[K] flowLine q g Ψ ρ σ,
            VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) E.toLinearMap := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  obtain ⟨e, hp⟩ := exists_equiv_of_count h0 h1
  obtain ⟨φ', hφ'⟩ := exists_hookHom_relabel e hp hφ
  exact ⟨relabelRow ρ e hp, σ.relabel e hp, φ', hρ.relabel _ _, hσ.relabel e hp, hφ', flowLineRelabel q g Ψ e hp ρ σ,
    isHom_flowLineRelabel e hp ρ σ φ' φ (negRelabel_hookHom e hp hφ' hφ)⟩

end Independence

end Hook

end W1Infinity.BRST
