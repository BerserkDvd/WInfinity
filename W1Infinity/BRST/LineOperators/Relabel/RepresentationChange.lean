module

public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces
public import W1Infinity.BRST.LineOperators.Spaces.InducedMaps
public import W1Infinity.BRST.LineOperators.Blocks.MatterModules

/-!
# The line spaces of isomorphic representations

Let `ρ` and `ρ'` be representations of `𝔤𝔩(M|L)`, or of `𝔤𝔩(M+n|L)` for `n ≥ 1`, and let `g` be a linear bijection from
the space of `ρ` to the space of `ρ'` that commutes with all matrix units. It is not assumed that `g` respects the
parities. For example, `ρ'` may be the same representation with the opposite parities. In this file the isomorphism `g`
is extended to the line spaces with the labels `ρ` and `ρ'`.

* `letterChange g hg`: let `D` be a list of operator products, and let `ρ`, `ρ'` be representations of the Lie
  superalgebra of its simple poles. A linear map `g : ρ → ρ'` that commutes with the action extends to a linear map
  `Voa (D.extend ρ) → Voa (D.extend ρ')` that commutes with the modes of all elements of `Voa D`. It maps the Weyl
  module to the Weyl module (`letterChange_mem_weyl`). If `g'` is a left inverse of `g`, then the map that belongs to
  `g'` is a left inverse on the Weyl module (`letterChange_letterChange`). So the Weyl modules are isomorphic if `g` is
  bijective.
* `matterChange Ψ g hg`: the same construction for the matter algebra with letters. It maps the matter module to the
  matter module (`matterChange_mem`).
* `matterLineChange Ψ g hg σ`: **the isomorphism of the line spaces for `N = M`**, from the label `ρ` to the label `ρ'`.
  If the basis of the second label `σ` is finite, it is an isomorphism of modules over every even vertex algebra with a
  homomorphism to the coset (`isHom_matterLineChange`).
* `Hook.hookLineChange q Ψ g hg σ`: **the isomorphism of the line spaces for `N = M + n`**, with the same property
  (`Hook.isHom_hookLineChange`). The map `Hook.negChange` for the affine algebra of `𝔭` preserves the closed vectors
  (`Hook.negChange_mem_closedWeyl`), because it corresponds to a map of the BRST complexes that commutes with the BRST
  operators (`Hook.complexChange_toComplexExt`, `Hook.complexChange_complexExtQ`).

The maps in this file are linear maps, not homomorphisms of vertex superalgebras. They exist by the universal properties
of the modules with letters (`exists_letterLift`, `exists_matterLift`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Weyl modules -/

section Weyl

variable {K G J J' : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G} {ρ : LetterRep D J} {ρ' : LetterRep D J'}
  (g : (J →₀ K) →ₗ[K] (J' →₀ K))
  (hg : ∀ a v, g (Finsupp.linearCombination K (ρ.act a) v) = Finsupp.linearCombination K (ρ'.act a) (g v))
include hg

/-- A linear map of the representations that commutes with the action extends to a linear map of the algebras with
letters that commutes with the modes of all elements of `Voa D`. -/
theorem exists_letterChange : ∃ L : (D.extend ρ).Voa →ₗ[K] (D.extend ρ').Voa,
    (∀ v, L (letterMap ρ v) = letterMap ρ' (g v)) ∧
      ∀ (u : D.Voa) (n : ℤ) v, L (prod (𝕜 := K) n (extendHom ρ u) v) = prod (𝕜 := K) n (extendHom ρ' u) (L v) :=
  exists_letterLift (extendHom ρ') ρ (F := letterMap ρ' ∘ₗ g)
    (fun a v => by
      rw [extendHom_gen, Voa.prod_gen]
      exact (op_letterMap_zero ρ' a (g v)).trans (congrArg _ (hg a v).symm))
    fun a n v => by
      rw [extendHom_gen, Voa.prod_gen]
      exact op_letterMap_pos ρ' a (by omega) (g v)

/-- **The map of the algebras with letters** that belongs to a linear map `g` of the representations which commutes with
the action. It commutes with the modes of all elements of `Voa D`. -/
def letterChange : (D.extend ρ).Voa →ₗ[K] (D.extend ρ').Voa := (exists_letterChange g hg).choose

/-- On the combinations of the letters the map is `g`. -/
theorem letterChange_letterMap (v : J →₀ K) : letterChange g hg (letterMap ρ v) = letterMap ρ' (g v) :=
  (exists_letterChange g hg).choose_spec.1 v

/-- The map commutes with the modes of the elements of `Voa D`. -/
theorem letterChange_prod (u : D.Voa) (n : ℤ) (v : (D.extend ρ).Voa) :
    letterChange g hg (prod (𝕜 := K) n (extendHom ρ u) v) = prod (𝕜 := K) n (extendHom ρ' u) (letterChange g hg v) :=
  (exists_letterChange g hg).choose_spec.2 u n v

/-- The map commutes with the modes of the fields of `D`. -/
theorem letterChange_op (a : G) (n : ℤ) (v : (D.extend ρ).Voa) :
    letterChange g hg (Voa.op _ (.inl a) n v) = Voa.op _ (.inl a) n (letterChange g hg v) := by
  rw [← Voa.prod_gen, ← extendHom_gen, letterChange_prod, extendHom_gen, Voa.prod_gen]

/-- **The map preserves the Weyl modules.** -/
theorem letterChange_mem_weyl {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) : letterChange g hg v ∈ weyl ρ' := by
  refine weyl_le ρ (S := (weyl ρ').comap (letterChange g hg)) (fun j => ?_) (fun a m v _ hv => ?_) hv
  · rw [Submodule.mem_comap, ← letterMap_single, letterChange_letterMap]
    exact letterMap_mem_weyl ρ' _
  · rw [Submodule.mem_comap, letterChange_op]
    exact op_mem_weyl ρ' a m hv

/-- **Inverse maps**: if `g' ∘ g` is the identity of `ρ`, then the composition of the two maps is the identity on the
Weyl module of `ρ`. -/
theorem letterChange_letterChange {g' : (J' →₀ K) →ₗ[K] (J →₀ K)}
    (hg' : ∀ a v, g' (Finsupp.linearCombination K (ρ'.act a) v) = Finsupp.linearCombination K (ρ.act a) (g' v))
    (h : ∀ v, g' (g v) = v) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) :
    letterChange g' hg' (letterChange g hg v) = v := by
  refine LinearMap.mem_eqLocus.mp (weyl_le ρ (S := LinearMap.eqLocus (letterChange g' hg' ∘ₗ letterChange g hg)
    LinearMap.id) (fun j => ?_) (fun a m v _ hv => ?_) hv)
  · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, ← letterMap_single, letterChange_letterMap,
      letterChange_letterMap, h]
    rfl
  · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply] at hv ⊢
    rw [letterChange_op, letterChange_op, hv]
    rfl

end Weyl

/-! ### The case `N = M` -/

section Matter

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J₁ J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  (Ψ : K) {ρ : GlRep K p J} {ρ₁ : GlRep K p J₁} (g : (J →₀ K) →ₗ[K] (J₁ →₀ K))
  (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
include hg

/-- A linear map of the representations that commutes with the matrix units extends to a linear map of the matter
algebras with letters that commutes with the modes of all elements of the matter algebra. -/
theorem exists_matterChange : ∃ L : MatterExt Ψ ρ →ₗ[K] MatterExt Ψ ρ₁,
    (∀ v, L (matterLetter Ψ ρ v) = matterLetter Ψ ρ₁ (g v)) ∧ ∀ (u : Matter p Ψ) (n : ℤ) v,
      L (prod (𝕜 := K) n (matterIncl Ψ ρ u) v) = prod (𝕜 := K) n (matterIncl Ψ ρ₁ u) (L v) :=
  exists_matterLift (matterIncl Ψ ρ₁) (F := matterLetter Ψ ρ₁ ∘ₗ g)
    (fun x v => (matterCurr_matterLetter Ψ ρ₁ x (g v)).trans (congrArg _ (hg x v).symm))
    (fun x n v => matterCurr_pos_matterLetter Ψ ρ₁ x n (g v)) fun a n v => matterPair_matterLetter Ψ ρ₁ a n (g v)

/-- **The map of the matter algebras with letters** that belongs to a linear map `g` of the representations which
commutes with the matrix units. It commutes with the modes of all elements of the matter algebra. -/
def matterChange : MatterExt Ψ ρ →ₗ[K] MatterExt Ψ ρ₁ := (exists_matterChange Ψ g hg).choose

/-- On the combinations of the letters the map is `g`. -/
theorem matterChange_matterLetter (v : J →₀ K) :
    matterChange Ψ g hg (matterLetter Ψ ρ v) = matterLetter Ψ ρ₁ (g v) :=
  (exists_matterChange Ψ g hg).choose_spec.1 v

/-- The map commutes with the modes of the elements of the matter algebra. -/
theorem matterChange_prod (u : Matter p Ψ) (n : ℤ) (v : MatterExt Ψ ρ) :
    matterChange Ψ g hg (prod (𝕜 := K) n (matterIncl Ψ ρ u) v) =
      prod (𝕜 := K) n (matterIncl Ψ ρ₁ u) (matterChange Ψ g hg v) :=
  (exists_matterChange Ψ g hg).choose_spec.2 u n v

/-- **The map preserves the matter modules.** -/
theorem matterChange_mem {v : MatterExt Ψ ρ} (hv : v ∈ matterModule Ψ ρ) :
    matterChange Ψ g hg v ∈ matterModule Ψ ρ₁ := by
  refine matterModule_le (S := (matterModule Ψ ρ₁).comap (matterChange Ψ g hg)) (fun j => ?_) (fun u n v hv => ?_) hv
  · rw [Submodule.mem_comap, ← letterMap_single]
    exact (matterChange_matterLetter Ψ g hg _).symm ▸ matterLetter_mem Ψ ρ₁ _
  · rw [Submodule.mem_comap, matterChange_prod]
    exact matterIncl_mem_stab Ψ ρ₁ u n _ hv

/-- **Inverse maps**: if `g' ∘ g` is the identity of `ρ`, then the composition of the two maps is the identity on the
matter module of `ρ`. -/
theorem matterChange_matterChange {g' : (J₁ →₀ K) →ₗ[K] (J →₀ K)} (hg' : ∀ x v, g' (ρ₁.op x v) = ρ.op x (g' v))
    (h : ∀ v, g' (g v) = v) {v : MatterExt Ψ ρ} (hv : v ∈ matterModule Ψ ρ) :
    matterChange Ψ g' hg' (matterChange Ψ g hg v) = v := by
  refine LinearMap.mem_eqLocus.mp (matterModule_le (S := LinearMap.eqLocus
    (matterChange Ψ g' hg' ∘ₗ matterChange Ψ g hg) LinearMap.id) (fun j => ?_) (fun u n v hv => ?_) hv)
  · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, ← letterMap_single]
    refine (congrArg (matterChange Ψ g' hg') (matterChange_matterLetter Ψ g hg _)).trans ?_
    rw [matterChange_matterLetter, h]
    rfl
  · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply] at hv ⊢
    rw [matterChange_prod, matterChange_prod, hv]
    rfl

omit hg [Algebra ℚ K] [Fintype I] in
/-- The inverse of a linear bijection that commutes with the matrix units commutes with the matrix units. -/
theorem GlRep.symm_op {g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)} (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v)) (x : I × I)
    (v : J₁ →₀ K) : g.symm (ρ₁.op x v) = ρ.op x (g.symm v) :=
  g.injective (by rw [g.apply_symm_apply, hg, g.apply_symm_apply])

omit hg in
/-- **Isomorphic representations have isomorphic line spaces for `N = M`.** Let `g` be a linear bijection from the space
of `ρ` to the space of `ρ₁` that commutes with the matrix units. It may change the parities. -/
def matterLineChange (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v)) (σ : GlRep K p J') :
    matterLine Ψ ρ σ ≃ₗ[K] matterLine Ψ ρ₁ σ :=
  homTransportEquiv (Equiv.refl I) (matterChange Ψ g.toLinearMap hg) (fun _ => matterChange_mem Ψ _ hg)
    (fun _ _ _ _ => matterChange_prod Ψ _ hg _ _ _) (fun _ _ => rfl)
    (fun v hv h => by rw [← matterChange_matterChange Ψ _ hg (GlRep.symm_op hg) g.symm_apply_apply hv, h, map_zero])
    (fun w hw => ⟨_, matterChange_mem Ψ _ (GlRep.symm_op hg) hw,
      matterChange_matterChange Ψ _ (GlRep.symm_op hg) hg g.apply_symm_apply hw⟩)
    fun _ => matterIncl_mem_stab Ψ ρ _

omit hg in
/-- The image of a homomorphism `Φ` consists of the images of the vectors `Φ_j`. -/
theorem matterLineChange_apply (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
    (σ : GlRep K p J') (Φ : matterLine Ψ ρ σ) (j : J') :
    (matterLineChange Ψ g hg σ Φ).1 j = matterChange Ψ g.toLinearMap hg (Φ.1 j) := rfl

omit hg in
variable {Ψ} in
/-- **The isomorphism of the line spaces is a homomorphism of modules** over every even vertex algebra `C` with a
homomorphism to the coset, if the basis of `σ` is finite. -/
theorem isHom_matterLineChange [Finite J'] (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
    (σ : GlRep K p J') {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (cornerCoset p Ψ).carrier) :
    letI := matterLineAct ρ σ f; letI := matterLineAct ρ₁ σ f
    VertexModule.IsHom K C (matterLineChange Ψ g hg σ).toLinearMap := fun n c Φ =>
  Subtype.ext (funext fun j => matterChange_prod Ψ g.toLinearMap hg (f c).1 n (Φ.1 j))

end Matter

/-! ### The case `N = M + n` -/

namespace Hook

section Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J₁ J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) {ρ : GlRep K (rowParity (n := n) p) J} {ρ₁ : GlRep K (rowParity (n := n) p) J₁}
  (g : (J →₀ K) →ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
include hg

omit [Algebra ℚ K] in
/-- The map `g` commutes with the action of the matrix units of degree `≤ 0` on the letters. -/
theorem negRep_comm (a : Neg I q) (v : J →₀ K) : g (Finsupp.linearCombination K ((negRep q Ψ ρ).act a) v) =
    Finsupp.linearCombination K ((negRep q Ψ ρ₁).act a) (g v) := hg a.1 v

omit [Algebra ℚ K] in
/-- The map `g` commutes with the action of the generators of the BRST complex on the letters. The ghosts act on the
letters by zero. -/
theorem complexRep_comm (a : (Row n I × Row n I) ⊕ (Pos I q ⊕ Pos I q)) (v : J →₀ K) :
    g (Finsupp.linearCombination K ((complexRep q Ψ ρ).act a) v) =
      Finsupp.linearCombination K ((complexRep q Ψ ρ₁).act a) (g v) := by
  rcases a with x | a
  · exact hg x v
  · exact ((congrArg g (linComb_eq_zero (fun _ => rfl) v)).trans (map_zero g)).trans
      (linComb_eq_zero (fun _ => rfl) (g v)).symm

/-- **The map of the affine algebras of `𝔭` with letters** that belongs to a linear map `g` of the representations which
commutes with the matrix units. -/
def negChange : NegExt q Ψ ρ →ₗ[K] NegExt q Ψ ρ₁ := letterChange g (negRep_comm q Ψ g hg)

/-- The map of the BRST complexes with letters that belongs to a linear map `g` of the representations which commutes
with the matrix units. -/
def complexChange : ComplexExt q Ψ ρ →ₗ[K] ComplexExt q Ψ ρ₁ := letterChange g (complexRep_comm q Ψ g hg)

/-- On the combinations of the letters the map is `g`. -/
theorem negChange_letterMap (v : J →₀ K) :
    negChange q Ψ g hg (letterMap (negRep q Ψ ρ) v) = letterMap (negRep q Ψ ρ₁) (g v) := letterChange_letterMap g _ v

/-- The map commutes with the modes of the elements of the affine algebra of `𝔭`. -/
theorem negChange_prod (u : NegAlgebra p q Ψ) (m : ℤ) (v : NegExt q Ψ ρ) :
    negChange q Ψ g hg (prod (𝕜 := K) m (negIncl q Ψ ρ u) v) =
      prod (𝕜 := K) m (negIncl q Ψ ρ₁ u) (negChange q Ψ g hg v) := letterChange_prod g _ u m v

/-- The map of the complexes commutes with the modes of the elements of the BRST complex without letters. -/
theorem complexChange_prod (u : HookComplex p q Ψ) (m : ℤ) (v : ComplexExt q Ψ ρ) :
    complexChange q Ψ g hg (prod (𝕜 := K) m (complexIncl q Ψ ρ u) v) =
      prod (𝕜 := K) m (complexIncl q Ψ ρ₁ u) (complexChange q Ψ g hg v) := letterChange_prod g _ _ m v

/-- **The map of the complexes commutes with the BRST operators.** -/
theorem complexChange_complexExtQ (v : ComplexExt q Ψ ρ) :
    complexChange q Ψ g hg (complexExtQ q Ψ ρ v) = complexExtQ q Ψ ρ₁ (complexChange q Ψ g hg v) :=
  complexChange_prod q Ψ g hg _ 0 v

omit hg in
/-- The homomorphism to the complex on the modes of the hatted currents. -/
private theorem toComplexExt_op (a : Neg I q) (m : ℤ) (v : NegExt q Ψ ρ) : toComplexExt q Ψ ρ (Voa.op _ (.inl a) m v) =
    prod (𝕜 := K) m (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen _ a))) (toComplexExt q Ψ ρ v) := by
  rw [← Voa.prod_gen, VertexAlgHom.map_prod, ← extendHom_gen, ← toComplexExt_negIncl]

/-- On the Weyl modules the maps correspond to each other under the homomorphisms from the affine algebras of `𝔭` to the
complexes. -/
theorem complexChange_toComplexExt {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    complexChange q Ψ g hg (toComplexExt q Ψ ρ v) = toComplexExt q Ψ ρ₁ (negChange q Ψ g hg v) := by
  refine LinearMap.mem_eqLocus.mp (weyl_le (negRep q Ψ ρ) (S := LinearMap.eqLocus
    (complexChange q Ψ g hg ∘ₗ (toComplexExt q Ψ ρ).toLinearMap)
    ((toComplexExt q Ψ ρ₁).toLinearMap ∘ₗ negChange q Ψ g hg)) (fun j => ?_) (fun a m v _ hv => ?_) hv)
  · rw [LinearMap.mem_eqLocus, ← letterMap_single]
    -- the homomorphisms to the complexes map the letters to the letters
    refine (congrArg (complexChange q Ψ g hg) (toComplexExt_letterMap q Ψ ρ _)).trans ?_
    change _ = toComplexExt q Ψ ρ₁ (negChange q Ψ g hg (letterMap _ _))
    rw [complexChange, negChange, letterChange_letterMap, letterChange_letterMap]
    exact (toComplexExt_letterMap q Ψ ρ₁ _).symm
  · rw [LinearMap.mem_eqLocus] at hv ⊢
    change complexChange q Ψ g hg (toComplexExt q Ψ ρ v) = toComplexExt q Ψ ρ₁ (negChange q Ψ g hg v) at hv
    change complexChange q Ψ g hg (toComplexExt q Ψ ρ (Voa.op _ (.inl a) m v)) =
      toComplexExt q Ψ ρ₁ (negChange q Ψ g hg (Voa.op _ (.inl a) m v))
    rw [toComplexExt_op, complexChange_prod, hv, negChange, letterChange_op, toComplexExt_op]

/-- **The map preserves the closed vectors of the Weyl modules.** -/
theorem negChange_mem_closedWeyl {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    negChange q Ψ g hg v ∈ closedWeyl q Ψ ρ₁ := by
  refine ⟨letterChange_mem_weyl g _ hv.1, ?_⟩
  change complexExtQ q Ψ ρ₁ (toComplexExt q Ψ ρ₁ (negChange q Ψ g hg v)) = 0
  rw [← complexChange_toComplexExt q Ψ g hg hv.1, ← complexChange_complexExtQ,
    show complexExtQ q Ψ ρ (toComplexExt q Ψ ρ v) = 0 from hv.2, map_zero]

omit hg

/-- **Isomorphic representations have isomorphic line spaces for `N = M + n`.** Let `g` be a linear bijection from the
space of `ρ` to the space of `ρ₁` that commutes with the matrix units. It may change the parities. -/
def hookLineChange (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v)) (σ : GlRep K p J') :
    hookLine q Ψ ρ σ ≃ₗ[K] hookLine q Ψ ρ₁ σ :=
  homTransportEquiv (Equiv.refl I) (negChange q Ψ g.toLinearMap hg) (fun _ => negChange_mem_closedWeyl q Ψ _ hg)
    (fun _ _ _ _ => negChange_prod q Ψ _ hg _ _ _) (fun _ _ => rfl)
    (fun v hv h => by
      rw [← letterChange_letterChange _ (negRep_comm q Ψ g.toLinearMap hg)
        (negRep_comm q Ψ g.symm.toLinearMap (GlRep.symm_op hg)) g.symm_apply_apply hv.1]
      exact (congrArg _ h).trans (map_zero _))
    (fun w hw => ⟨_, negChange_mem_closedWeyl q Ψ g.symm.toLinearMap (GlRep.symm_op hg) hw,
      letterChange_letterChange _ (negRep_comm q Ψ g.symm.toLinearMap (GlRep.symm_op hg))
        (negRep_comm q Ψ g.toLinearMap hg) g.apply_symm_apply hw.1⟩)
    fun x => negIncl_mem_stab q Ψ ρ (innerCurr_mem p q Ψ x)

/-- The image of a homomorphism `Φ` consists of the images of the vectors `Φ_j`. -/
theorem hookLineChange_apply (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
    (σ : GlRep K p J') (Φ : hookLine q Ψ ρ σ) (j : J') :
    (hookLineChange q Ψ g hg σ Φ).1 j = negChange q Ψ g.toLinearMap hg (Φ.1 j) := rfl

variable {q Ψ} in
/-- **The isomorphism of the line spaces is a homomorphism of modules** over every even vertex algebra `C` with a
homomorphism to the coset, if the basis of `σ` is finite. -/
theorem isHom_hookLineChange [Finite J'] (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K)) (hg : ∀ x v, g (ρ.op x v) = ρ₁.op x (g v))
    (σ : GlRep K p J') {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := hookLineAct ρ f σ; letI := hookLineAct ρ₁ f σ
    VertexModule.IsHom K C (hookLineChange q Ψ g hg σ).toLinearMap := fun m c Φ =>
  Subtype.ext (funext fun j => negChange_prod q Ψ g.toLinearMap hg (f c).1 m (Φ.1 j))

end Hook

end Hook

end W1Infinity.BRST
