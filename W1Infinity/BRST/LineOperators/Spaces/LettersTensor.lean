module

public import VertexAlgebraTools.Constructions.TensorSubspaces
public import VertexAlgebraTools.WeylModules.Reindexing
public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces
public import VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules

/-!
# Letters and tensor products

Let `D₁` and `D₂` be lists of linear operator products, and let `ρ` be a representation for `D₁` with the basis `m_j`.
Let the fields of `D₂` act on the letters `m_j` by zero (`LetterRep.sumZero`, defined in `HookSpaces`). This file shows
that the algebra of `D₁.sum D₂` with these letters is the tensor product of the algebra of `D₁` with the letters and of
the algebra of `D₂`.

* `letterTensorHom`, `letterTensorHom_bijective`: the isomorphism
  `Voa ((D₁.sum D₂).extend ρ) ≅ Voa (D₁.extend ρ) ⊗ Voa D₂`.
* `map_letterTensorHom_weyl`: **it maps the Weyl module to the tensor product of the Weyl module over `D₁` and of the
  algebra of `D₂`.**
* `complexExtTensor`: for the BRST complex of the Drinfeld–Sokolov reduction with the letters of a representation `ρ` of
  `𝔤𝔩(M+n|L)` this is the isomorphism

      ComplexExt q Ψ ρ ≅ V^Ψ(𝔤𝔩(M+n|L))[ρ] ⊗ ghosts(𝔪),

  where the first factor is the affine vertex superalgebra with the letters of `ρ`. The Weyl module of the letters in
  `ComplexExt q Ψ ρ` is mapped to `V^Ψ_ρ ⊗ ghosts(𝔪)` (`map_complexExtTensor_weyl`), and the BRST operator to the zero
  mode of the BRST vector of `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` (`complexExtTensor_complexExtQ`). So the Weyl module of the
  letters is the complex whose cohomology is the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ`.

*Proof.* The two lists of generators differ only by the names of the generators (`isReindexing_sumLetterEquiv`), so the
first statement follows from the isomorphism for the union of two lists. The image of the Weyl module contains the
vectors `m_j ⊗ 1` and is stable under the modes of the fields `a ⊗ 1` and `1 ⊗ b`. By induction it contains all vectors
`m_j ⊗ w`, and then all vectors `u ⊗ w` with an element `u` of the Weyl module over `D₁`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

end W1Infinity.BRST

namespace VertexAlgebraTools.LinearOPE

open W1Infinity W1Infinity.BRST VertexSuperAlgebra

open scoped TensorProduct

/-! ### Letters for the first factor -/

section Sum

variable {R G₁ G₂ J : Type*} [CommRing R] {D₁ : LinearOPE R G₁} (ρ : LetterRep D₁ J) (D₂ : LinearOPE R G₂)

/-- The bijection between the two lists of generators: the first list has the generators of `D₁`, of `D₂` and the
letters, and the second one the generators of `D₁`, the letters and the generators of `D₂`. -/
def sumLetterEquiv (G₁ G₂ J : Type*) : (G₁ ⊕ G₂) ⊕ J ≃ (G₁ ⊕ J) ⊕ G₂ where
  toFun := Sum.elim (Sum.map .inl id) fun j => .inl (.inr j)
  invFun := Sum.elim (Sum.map .inl id) fun b => .inl (.inr b)
  left_inv := by rintro ((a | b) | j) <;> rfl
  right_inv := by rintro ((a | j) | b) <;> rfl

/-- The simple poles of the two lists of generators agree. -/
private theorem sumLetterEquiv_lin (x y : (G₁ ⊕ G₂) ⊕ J) :
    ((D₁.extend ρ).sum D₂).lin (sumLetterEquiv G₁ G₂ J x) (sumLetterEquiv G₁ G₂ J y) =
      (((D₁.sum D₂).extend (ρ.sumZero D₂)).lin x y).mapDomain (sumLetterEquiv G₁ G₂ J) := by
  set e := sumLetterEquiv G₁ G₂ J
  let i₁ : G₁ → G₁ ⊕ J := .inl
  let i₂ : G₁ ⊕ J → (G₁ ⊕ J) ⊕ G₂ := .inl
  let i₃ : J → G₁ ⊕ J := .inr
  let k₁ : G₁ → G₁ ⊕ G₂ := .inl
  let k₂ : G₁ ⊕ G₂ → (G₁ ⊕ G₂) ⊕ J := .inl
  let k₃ : G₂ → G₁ ⊕ G₂ := .inr
  let k₄ : J → (G₁ ⊕ G₂) ⊕ J := .inr
  let i₄ : G₂ → (G₁ ⊕ J) ⊕ G₂ := .inr
  have h0 : (0 : (G₁ ⊕ G₂) ⊕ J →₀ R).mapDomain e = 0 := Finsupp.mapDomain_zero
  have h0' : (0 : G₁ ⊕ G₂ →₀ R).mapDomain k₂ = 0 := Finsupp.mapDomain_zero
  -- the letters
  have hj : ∀ l : J →₀ R, (l.mapDomain i₃).mapDomain i₂ = (l.mapDomain k₄).mapDomain e := fun l => by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
  rcases x with (a | b) | i <;> rcases y with (a' | b') | j
  · change ((D₁.lin a a').mapDomain i₁).mapDomain i₂ = (((D₁.lin a a').mapDomain k₁).mapDomain k₂).mapDomain e
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  · exact h0.symm.trans (congrArg _ h0'.symm)
  · exact hj (ρ.act a j)
  · exact h0.symm.trans (congrArg _ h0'.symm)
  · change (D₂.lin b b').mapDomain i₄ = (((D₂.lin b b').mapDomain k₃).mapDomain k₂).mapDomain e
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  · exact h0.symm.trans (congrArg _ (Finsupp.mapDomain_zero (f := k₄)).symm)
  · change (-Parity.koszulSign R (D₁.par a') (ρ.par i) • (ρ.act a' i).mapDomain i₃).mapDomain i₂ =
      (-Parity.koszulSign R (D₁.par a') (ρ.par i) • (ρ.act a' i).mapDomain k₄).mapDomain e
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, hj]
  · change (0 : (G₁ ⊕ J) ⊕ G₂ →₀ R) =
      (-Parity.koszulSign R (D₂.par b') (ρ.par i) • (0 : J →₀ R).mapDomain k₄).mapDomain e
    rw [Finsupp.mapDomain_zero, smul_zero, h0]
  · exact (Finsupp.mapDomain_zero (f := i₂)).trans h0.symm

/-- The parities of the two lists of generators agree. -/
private theorem sumLetterEquiv_par (x : (G₁ ⊕ G₂) ⊕ J) : ((D₁.sum D₂).extend (ρ.sumZero D₂)).par x =
    ((D₁.extend ρ).sum D₂).par (sumLetterEquiv G₁ G₂ J x) := by rcases x with (a | b) | j <;> rfl

/-- The vacuum terms of the two lists of generators agree. -/
private theorem sumLetterEquiv_const (x y : (G₁ ⊕ G₂) ⊕ J) :
    ((D₁.sum D₂).extend (ρ.sumZero D₂)).simple x y =
        ((D₁.extend ρ).sum D₂).simple (sumLetterEquiv G₁ G₂ J x) (sumLetterEquiv G₁ G₂ J y) ∧
      ((D₁.sum D₂).extend (ρ.sumZero D₂)).double x y =
        ((D₁.extend ρ).sum D₂).double (sumLetterEquiv G₁ G₂ J x) (sumLetterEquiv G₁ G₂ J y) := by
  rcases x with (a | b) | j <;> rcases y with (a' | b') | j' <;> exact ⟨rfl, rfl⟩

/-- **The two lists of generators have the same operator products**: the union of `D₁` and `D₂`, with the letters, and
the union of `D₁` with the letters and of `D₂`. -/
theorem isReindexing_sumLetterEquiv : IsReindexing ((D₁.sum D₂).extend (ρ.sumZero D₂)) ((D₁.extend ρ).sum D₂)
    (sumLetterEquiv G₁ G₂ J) where
  par := sumLetterEquiv_par ρ D₂
  lin x y z := by
    rw [sumLetterEquiv_lin, Finsupp.mapDomain_apply_of_injective (sumLetterEquiv G₁ G₂ J).injective]
  simple x y := (sumLetterEquiv_const ρ D₂ x y).1
  double x y := (sumLetterEquiv_const ρ D₂ x y).2

variable [Algebra ℚ R]

/-- **The isomorphism with the tensor product.** It maps the fields `a` of `D₁` and the letters `m_j` to `a ⊗ 1` and
`m_j ⊗ 1`, and the fields `b` of `D₂` to `1 ⊗ b`. -/
def letterTensorHom :
    VertexAlgHom R ((D₁.sum D₂).extend (ρ.sumZero D₂)).Voa ((D₁.extend ρ).Voa ⊗[R] D₂.Voa) :=
  (toTensor (D₁.extend ρ) D₂).comp (isReindexing_sumLetterEquiv ρ D₂).hom

/-- The value on a field of the first factor. -/
theorem letterTensorHom_inl (a : G₁) : letterTensorHom ρ D₂ (Voa.gen _ (.inl (.inl a))) =
    Voa.gen (D₁.extend ρ) (.inl a) ⊗ₜ[R] vac (𝕜 := R) :=
  (congrArg (toTensor _ _) ((isReindexing_sumLetterEquiv ρ D₂).hom_gen (.inl (.inl a)))).trans (toTensor_inl _ _ _)

/-- The value on a field of the second factor. -/
theorem letterTensorHom_inr (b : G₂) : letterTensorHom ρ D₂ (Voa.gen _ (.inl (.inr b))) =
    vac (𝕜 := R) ⊗ₜ[R] Voa.gen D₂ b :=
  (congrArg (toTensor _ _) ((isReindexing_sumLetterEquiv ρ D₂).hom_gen (.inl (.inr b)))).trans (toTensor_inr _ _ _)

/-- The value on a letter. -/
theorem letterTensorHom_letter (j : J) : letterTensorHom ρ D₂ (letterVec (ρ.sumZero D₂) j) =
    letterVec ρ j ⊗ₜ[R] vac (𝕜 := R) :=
  (congrArg (toTensor _ _) ((isReindexing_sumLetterEquiv ρ D₂).hom_gen (.inr j))).trans (toTensor_inl _ _ _)

/-- **The algebra with letters for the first factor is a tensor product.** -/
theorem letterTensorHom_bijective : Function.Bijective (letterTensorHom ρ D₂) :=
  (tensorEquiv (D₁.extend ρ) D₂).bijective.comp (isReindexing_sumLetterEquiv ρ D₂).hom_bijective

/-- **The Weyl module** in the algebra of `D₁.sum D₂` with letters is the tensor product of the Weyl module over `D₁`
and of the algebra of `D₂`. -/
theorem map_letterTensorHom_weyl :
    (weyl (ρ.sumZero D₂)).map (letterTensorHom ρ D₂).toLinearMap = tmulSpan (weyl ρ) ⊤ := by
  set P := (weyl (ρ.sumZero D₂)).map (letterTensorHom ρ D₂).toLinearMap with hP
  -- the image is stable under the modes of the generators
  have h1 : ∀ (a : G₁) (m : ℤ), ∀ x ∈ P, prod (𝕜 := R) m (Voa.gen (D₁.extend ρ) (.inl a) ⊗ₜ[R] vac (𝕜 := R)) x ∈ P := by
    rintro a m _ ⟨v, hv, rfl⟩
    refine ⟨Voa.op _ (.inl (.inl a)) m v, op_mem_weyl _ _ m hv, ?_⟩
    change letterTensorHom ρ D₂ (Voa.op _ (.inl (.inl a)) m v) = _
    rw [← Voa.prod_gen, VertexAlgHom.map_prod, letterTensorHom_inl]
    rfl
  have h2 : ∀ (b : G₂) (m : ℤ), ∀ x ∈ P, prod (𝕜 := R) m (vac (𝕜 := R) ⊗ₜ[R] Voa.gen D₂ b) x ∈ P := by
    rintro b m _ ⟨v, hv, rfl⟩
    refine ⟨Voa.op _ (.inl (.inr b)) m v, op_mem_weyl _ _ m hv, ?_⟩
    change letterTensorHom ρ D₂ (Voa.op _ (.inl (.inr b)) m v) = _
    rw [← Voa.prod_gen, VertexAlgHom.map_prod, letterTensorHom_inr]
    rfl
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (weyl_le _ (fun j => ?_) fun x m v _ hv => ?_)) ?_
  · change letterTensorHom ρ D₂ (letterVec _ j) ∈ tmulSpan (weyl ρ) ⊤
    rw [letterTensorHom_letter]
    exact tmul_mem_tmulSpan (letterVec_mem_weyl ρ j) Submodule.mem_top
  · have hv' : letterTensorHom ρ D₂ v ∈ tmulSpan (weyl ρ) ⊤ := hv
    change letterTensorHom ρ D₂ (Voa.op _ (.inl x) m v) ∈ tmulSpan (weyl ρ) ⊤
    rw [← Voa.prod_gen, VertexAlgHom.map_prod]
    rcases x with a | b
    · rw [letterTensorHom_inl]
      exact VertexAlgebraTools.inl_mem_stab (W := D₂.Voa) (M := ⊤) (a := Voa.gen (D₁.extend ρ) (.inl a))
        (fun m v hv => by rw [Voa.prod_gen]; exact op_mem_weyl ρ a m hv) m _ hv'
    · rw [letterTensorHom_inr]
      exact VertexAlgebraTools.inr_mem_stab (V := (D₁.extend ρ).Voa) (N := weyl ρ) (M := ⊤) (Voa.gen_homog D₂ b)
        (fun q v hv => proj_mem_weyl ρ q hv) (fun _ _ _ => Submodule.mem_top) m _ hv'
  · -- the vectors `m_j ⊗ w`
    have h3 : ∀ (j : J) (w : D₂.Voa), letterVec ρ j ⊗ₜ[R] w ∈ P := fun j w => by
      have h : P.comap (TensorProduct.mk R (D₁.extend ρ).Voa D₂.Voa (letterVec ρ j)) = ⊤ := by
        refine Voa.eq_top_of_mem _ ?_ fun b m w hw => ?_
        · exact ⟨letterVec _ j, letterVec_mem_weyl _ j, letterTensorHom_letter ρ D₂ j⟩
        · change letterVec ρ j ⊗ₜ[R] Voa.op D₂ b m w ∈ P
          rw [← Voa.prod_gen, VertexAlgebraTools.tmul_prod (Voa.gen_homog D₂ b) (Voa.gen_homog (D₁.extend ρ) (.inr j))]
          exact P.smul_mem _ (h2 b m _ hw)
      exact (h ▸ Submodule.mem_top : w ∈ P.comap (TensorProduct.mk R (D₁.extend ρ).Voa D₂.Voa (letterVec ρ j)))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, w, -, rfl⟩
    refine weyl_le ρ (S := P.comap ((TensorProduct.mk R (D₁.extend ρ).Voa D₂.Voa).flip w)) (fun j => h3 j w)
      (fun a m v _ hv => ?_) hu
    change Voa.op (D₁.extend ρ) (.inl a) m v ⊗ₜ[R] w ∈ P
    rw [← Voa.prod_gen, ← tensor_prod_vac_right_tmul]
    exact h1 a m _ hv

end Sum

end VertexAlgebraTools.LinearOPE

namespace W1Infinity.BRST

open VertexAlgebraTools LinearOPE VertexSuperAlgebra

open scoped TensorProduct

/-! ### The Drinfeld–Sokolov complex -/

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The BRST complex with letters is a tensor product**: the homomorphism from `ComplexExt q Ψ ρ` to the tensor
product of the affine vertex superalgebra `V^Ψ(𝔤𝔩(M+n|L))` with the letters of `ρ` and of the algebra of the ghosts of
`𝔪`. -/
def complexExtTensor : VertexAlgHom K (ComplexExt q Ψ ρ)
    (ρ.Ext (Ψ - sdim K (rowParity (n := n) p)) 1 ⊗[K] FreePairs K (posLie K p q).ghostPar) :=
  letterTensorHom (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) (pairOPE K (posLie K p q).ghostPar)

/-- The homomorphism from the BRST complex with letters to the tensor product is bijective. -/
theorem complexExtTensor_bijective : Function.Bijective (complexExtTensor q Ψ ρ) := letterTensorHom_bijective _ _

/-- On the BRST complex `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` the isomorphism is the inclusion in the algebra with letters, times
the identity. -/
theorem complexExtTensor_complexIncl (u : HookComplex p q Ψ) : complexExtTensor q Ψ ρ (complexIncl q Ψ ρ u) =
    superTensorHom (extendHom (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)) (VertexAlgHom.id _) u := by
  obtain ⟨v, rfl⟩ := (complexHom_bijective p q Ψ).2 u
  have h : ((complexExtTensor q Ψ ρ).comp (complexIncl q Ψ ρ)).comp (complexHom p q Ψ) =
      (superTensorHom (extendHom (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)) (VertexAlgHom.id _)).comp
        (complexHom p q Ψ) := Voa.hom_ext fun a => by
    change complexExtTensor q Ψ ρ (complexIncl q Ψ ρ (complexHom p q Ψ (Voa.gen _ a))) =
      superTensorHom _ _ (complexHom p q Ψ (Voa.gen _ a))
    rcases a with x | a
    · rw [complexHom_curr, complexIncl_hookCurr]
      refine (letterTensorHom_inl _ _ x).trans ?_
      change _ = extendHom _ (Voa.gen _ x) ⊗ₜ[K] vac (𝕜 := K)
      rw [extendHom_gen]
    · rw [show complexHom p q Ψ (Voa.gen _ (.inr a)) = (hookGhosts p q Ψ).φ a from toTensor_inr _ _ a,
        complexIncl_ghost]
      refine (letterTensorHom_inr _ _ a).trans ?_
      change _ = extendHom _ (vac (𝕜 := K)) ⊗ₜ[K] Voa.gen _ a
      rw [VertexAlgHom.map_vac]
  exact DFunLike.congr_fun h v

/-- **The BRST operator on the tensor product** is the zero mode of the BRST vector of `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)`,
considered as an element of the tensor product of the algebra with letters and of the ghosts. -/
theorem complexExtTensor_complexExtQ (v : ComplexExt q Ψ ρ) :
    complexExtTensor q Ψ ρ (complexExtQ q Ψ ρ v) = prod (𝕜 := K) 0 (superTensorHom
      (extendHom (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)) (VertexAlgHom.id _) (hookMatter p q Ψ).q)
        (complexExtTensor q Ψ ρ v) := by
  rw [complexExtQ, VertexAlgHom.map_prod, complexExtTensor_complexIncl]

/-- **The complex for the reduction of the Weyl module `V^Ψ_ρ`** is `V^Ψ_ρ ⊗ ghosts(𝔪)`: the isomorphism with the tensor
product maps the Weyl module of the letters in `ComplexExt q Ψ ρ` to this subspace. -/
theorem map_complexExtTensor_weyl :
    (weyl (complexRep q Ψ ρ)).map (complexExtTensor q Ψ ρ).toLinearMap = tmulSpan (ρ.weylModule Ψ) ⊤ :=
  map_letterTensorHom_weyl _ _

end Hook

end W1Infinity.BRST
