module

public import RectangularW.Definition
public import VertexAlgebraTools.Constructions.Generators

import VertexAlgebraTools.Constructions.GeneratedImages

/-!
# The universal property of `W_{1+∞}` with matrix coefficients

Let `W` be a vertex algebra over `R` and `u = (uₛ^{ab})` a family of vectors of `W`. The linear map `MatW1Inf.eval u`
maps every ordered word in the generators of `MatW1Inf I R ε₁ ε₃ c` to the same word in the `uₛ^{ab}`.

**Theorem** (`MatW1Inf.eval_isVertexHom`). Let multiplication by `ε₃` be injective on `R` and on `W`, for example let
`ε₃` be invertible, and let the matrices have at least two rows. If the `uₛ^{ab}` have the operator products
`MatrixOPE ε₁ ε₃ c`, that is, the products of the fields of weight one with all fields and the products
`u₁^{ab}₍₀₎uₛ` with `a ≠ b`, then `eval u` is a homomorphism of vertex algebras. It is the only one that maps the
generators to the `uₛ^{ab}` (`MatW1Inf.hom_ext`). So the homomorphisms `MatW1Inf I R ε₁ ε₃ c → W` are the same as such
families (`MatW1Inf.homEquiv`).

*Proof.* The pairs of the generators and the `uₛ^{ab}` have the operator products `MatrixOPE ε₁ ε₃ c` in the product
of the two vertex algebras. So the closure theorem `SpinTwoData.wtBound` applies to them: the span of the words in the
pairs is closed under all products and is spanned by the ordered words. Its condition on `ε₃` holds: if `ε₃z` is a
combination of ordered words in the pairs, the first components show that the coefficients are `ε₃` times the
coordinates of the first component of `z`; since multiplication by `ε₃` is injective on `R` and on `W`, `z` is the
combination of the same words with these coordinates. Since the ordered words in the generators are a basis, this span
is the graph of `eval u`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

section Pair

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W] {I : Type*} [DecidableEq I] {ε₁ ε₃ c : R} {u : ℕ → I → I → V} {u' : ℕ → I → I → W}

omit [DecidableEq I] in
private theorem tail_pair (f : ℕ → R) (x : R) (s : ℕ) (a b a' b' : I) :
    tail f x (fun s a b => (u s a b, u' s a b)) s a b a' b' = (tail f x u s a b a' b', tail f x u' s a b a' b') :=
  Prod.ext (map_tail (isVertexHom_fst R V W) _ _ _ _ _ _ _ _) (map_tail (isVertexHom_snd R V W) _ _ _ _ _ _ _ _)

/-- Two families with the operator products `MatrixOPE ε₁ ε₃ c` give one in the product of the vertex algebras. -/
theorem MatrixOPE.pair (H : MatrixOPE ε₁ ε₃ c u) (H' : MatrixOPE ε₁ ε₃ c u') :
    MatrixOPE ε₁ ε₃ c fun s a b => (u s a b, u' s a b) where
  one_zero s a b a' b' := Prod.ext (H.one_zero s a b a' b') (H'.one_zero s a b a' b')
  one_succ r n a b a' b' := Prod.ext (H.one_succ r n a b a' b') (H'.one_succ r n a b a' b')
  one_top s a b a' b' := Prod.ext (H.one_top s a b a' b') (H'.one_top s a b a' b')
  one_gt h a b a' b' := Prod.ext (H.one_gt h a b a' b') (H'.one_gt h a b a' b')
  two_zero a b hab s a' b' := by
    rw [tail_pair, tail_pair]
    exact Prod.ext (H.two_zero a b hab s a' b') (H'.two_zero a b hab s a' b')

end Pair

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R} {W : Type*} [AddCommGroup W] [Module R W]
  [VertexAlgebra R W]

/-- The linear map that maps the ordered words in the generators to the same words in the vectors `uₛ^{ab}`. -/
def eval (u : ℕ → I → I → W) : MatW1Inf I R ε₁ ε₃ c →ₗ[R] W :=
  basis.constr R fun m => modeWord R (matGen u) (ordered m)

/-- The image of a basis vector. -/
theorem eval_basis (u : ℕ → I → I → W) (m : MatMonomial I) :
    eval u (basis m : MatW1Inf I R ε₁ ε₃ c) = modeWord R (matGen u) (ordered m) := Module.Basis.constr_basis _ _ _ _

/-- The image of a generator. -/
@[simp] theorem eval_gen (u : ℕ → I → I → W) (s : ℕ) (a b : I) : eval u (gen ε₁ ε₃ c s a b) = u s a b := by
  rw [gen, eval_basis, ordered, Multiset.toList_singleton, modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero,
    prod_vac_neg_one]
  rfl

/-- A linear combination of ordered words in the vectors `uₛ^{ab}`. -/
theorem eval_eq_linearCombination (u : ℕ → I → I → W) (x : MatW1Inf I R ε₁ ε₃ c) :
    eval u x = Finsupp.linearCombination R (fun m => modeWord R (matGen u) (ordered m)) x.coeff := by
  rw [eval, Module.Basis.constr_apply, Finsupp.linearCombination_apply]; rfl

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- The vacuum is the basis vector of the empty word. -/
theorem vac_eq_basis : vac (𝕜 := R) = (basis 0 : MatW1Inf I R ε₁ ε₃ c) := spec_single 0

variable (ε₁ ε₃ c) in
/-- **Strong generation.** Every vector is a combination of words in the generators. -/
theorem allWords_gen : allWords R (matGen (gen (I := I) ε₁ ε₃ c)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  exact Submodule.subset_span ⟨ordered m, (basis_eq_modeWord m).symm⟩

variable (ε₁ ε₃ c) in
/-- The generators `uₛ^{ab}` generate `W_{1+∞}` with matrix coefficients as a vertex algebra. -/
theorem vertexClosure_gen : vertexClosure R (Set.range (matGen (gen (I := I) ε₁ ε₃ c))) = ⊤ :=
  vertexClosure_eq_top (allWords_gen ε₁ ε₃ c)

/-- A homomorphism is determined by the images of the generators. -/
theorem isVertexHom_ext {S : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} {W : Type*} [AddCommGroup W] [Module S W]
    [VertexAlgebra S W] {φ χ : MatW1Inf I R ε₁ ε₃ c →ₛₗ[σ] W} (hφ : IsVertexHom φ) (hχ : IsVertexHom χ)
    (h : ∀ s a b, φ (gen ε₁ ε₃ c s a b) = χ (gen ε₁ ε₃ c s a b)) : φ = χ :=
  hφ.ext_of_words hχ (allWords_gen ε₁ ε₃ c) fun i => h i.1 i.2.1 i.2.2

/-- Homomorphisms of vertex algebras are determined by the images of the generators. -/
theorem hom_ext {f g : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c) W}
    (h : ∀ s a b, f (gen ε₁ ε₃ c s a b) = g (gen ε₁ ε₃ c s a b)) : f = g :=
  VertexAlgHom.ext fun x => LinearMap.congr_fun (isVertexHom_ext (isVertexHom_of_hom f) (isVertexHom_of_hom g) h) x

/-! ### The graph of the evaluation map -/

section Graph

variable (ε₁ ε₃ c) in
/-- The generators, paired with the vectors `uₛ^{ab}`. -/
def genPair (u : ℕ → I → I → W) (s : ℕ) (a b : I) : MatW1Inf I R ε₁ ε₃ c × W := (gen ε₁ ε₃ c s a b, u s a b)

variable (u : ℕ → I → I → W)

/-- The words in the pairs are the pairs of the words. -/
theorem modeWord_genPair (m : MatMonomial I) :
    modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m) = (basis m, modeWord R (matGen u) (ordered m)) :=
  (modeWord_pair (R := R) (matGen (gen ε₁ ε₃ c)) (matGen u) (ordered m)).trans
    (congrArg (fun x => (x, modeWord R (matGen u) (ordered m))) (basis_eq_modeWord m).symm)

/-- The combinations of ordered words in the pairs are the points of the graph of `eval u`. -/
theorem linearCombination_genPair (l : MatMonomial I →₀ R) :
    Finsupp.linearCombination R (fun m => modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m)) l =
      (⟨l⟩, eval u (⟨l⟩ : MatW1Inf I R ε₁ ε₃ c)) := by
  have h1 : (⟨l⟩ : MatW1Inf I R ε₁ ε₃ c) = Finsupp.linearCombination R (basis (ε₁ := ε₁) (ε₃ := ε₃) (c := c)) l :=
    ((basis (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).linearCombination_repr ⟨l⟩).symm
  have h2 : ∀ x : MatMonomial I →₀ R,
      Finsupp.linearCombination R (fun m => modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m)) x =
        ((LinearMap.id : MatW1Inf I R ε₁ ε₃ c →ₗ[R] _).prod (eval u))
          (Finsupp.linearCombination R (basis (ε₁ := ε₁) (ε₃ := ε₃) (c := c)) x) := fun x => by
    rw [← LinearMap.comp_apply]
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_) x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
      modeWord_genPair]
    exact Prod.ext rfl (eval_basis u m).symm
  rw [h2, ← h1]
  rfl

/-- Let all singular products of the pairs be combinations of words. Then the words in the pairs span the graph of
`eval u`. -/
theorem mem_allWords_genPair (hb : ∀ Δ, WtBound R (matGen (genPair ε₁ ε₃ c u)) matWt Δ)
    {z : MatW1Inf I R ε₁ ε₃ c × W} : z ∈ allWords R (matGen (genPair ε₁ ε₃ c u)) ↔ z.2 = eval u z.1 := by
  constructor
  · intro hz
    have h1 : allWords R (matGen (genPair ε₁ ε₃ c u)) ≤
        LinearMap.range (Finsupp.linearCombination R fun m => modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      have h2 := (hb (listDeg matWt l)).le_sorted PointSeq.ordered_perm le_rfl
        (word_mem_wtSpan (R := R) (g := matGen (genPair ε₁ ε₃ c u)) (wt := matWt) (l := l) le_rfl le_rfl)
      refine (Submodule.span_le (p := LinearMap.range _)).mpr ?_ h2
      rintro _ ⟨l', _, _, rfl⟩
      exact ⟨Finsupp.single (l' : MatMonomial I) 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
    obtain ⟨l, rfl⟩ := h1 hz
    rw [linearCombination_genPair]
  · intro hz
    have h1 : z =
        Finsupp.linearCombination R (fun m => modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m)) z.1.coeff := by
      rw [linearCombination_genPair]; exact Prod.ext rfl hz
    rw [h1, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Let all singular products of the pairs of the generators and the `uₛ^{ab}` be combinations of words. Then `eval u`
is a homomorphism. -/
theorem eval_isVertexHom_of_wtBound (hb : ∀ Δ, WtBound R (matGen (genPair ε₁ ε₃ c u)) matWt Δ) :
    IsVertexHom (eval u : MatW1Inf I R ε₁ ε₃ c →ₗ[R] W) where
  map_vac := by rw [vac_eq_basis, eval_basis, ordered, Multiset.toList_zero, modeWord_nil]
  map_prod n x y := by
    have h : ∀ x : MatW1Inf I R ε₁ ε₃ c, (x, eval u x) ∈ allWords R (matGen (genPair ε₁ ε₃ c u)) := fun x =>
      (mem_allWords_genPair u hb).mpr rfl
    exact ((mem_allWords_genPair u hb).mp ((WtBound.poleBound hb).allWords_prod_mem (h x) (h y) n)).symm

/-- Let multiplication by `ε₃` be injective on `R` and on `W`. If `ε₃ z` is a combination of ordered words in the pairs,
then `z` is one. -/
theorem genPair_saturated (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) (w : ℤ) (d : ℕ)
    (z : MatW1Inf I R ε₁ ε₃ c × W)
    (hz : ε₃ • z ∈
      sortedSpan R (matGen (genPair ε₁ ε₃ c u)) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d) :
    z ∈ sortedSpan R (matGen (genPair ε₁ ε₃ c u)) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d := by
  let T : Set (MatMonomial I) := {m | (wordWt matWt (ordered m) : ℤ) ≤ w ∧ listDeg matWt (ordered m) ≤ d}
  let v : MatMonomial I → MatW1Inf I R ε₁ ε₃ c × W := fun m => modeWord R (matGen (genPair ε₁ ε₃ c u)) (ordered m)
  have hT : sortedSpan R (matGen (genPair ε₁ ε₃ c u)) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d =
      Submodule.span R (v '' T) := by
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨l, h1, h2, rfl⟩
      have h3 := PointSeq.ordered_perm l
      exact ⟨l, ⟨by rwa [wordWt_perm matWt h3], by rwa [listDeg_perm matWt h3]⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨ordered m, h1, h2, congrArg v (coe_ordered m).symm⟩
  rw [hT, Finsupp.mem_span_image_iff_linearCombination] at hz ⊢
  obtain ⟨l, hl, hlz⟩ := hz
  rw [linearCombination_genPair] at hlz
  -- the coordinates of the first component of `ε₃ z`
  have h1 : l = ε₃ • z.1.coeff := congrArg (fun x => x.1.coeff) hlz
  refine ⟨z.1.coeff, fun m hm => hl ?_, ?_⟩
  · rw [Finset.mem_coe, Finsupp.mem_support_iff] at hm ⊢
    rw [h1, Finsupp.smul_apply]
    exact fun h => hm (hR (h.trans (smul_zero ε₃).symm))
  · rw [linearCombination_genPair]
    refine Prod.ext rfl (hW ?_)
    have h2 := congrArg Prod.snd hlz
    subst h1
    change ε₃ • eval u z.1 = ε₃ • z.2
    rw [← map_smul]
    exact h2

end Graph

/-! ### The universal property -/

/-- **The universal property.** Let multiplication by `ε₃` be injective on `R` and on `W`. If the vectors `uₛ^{ab}`
have the operator products of the generators with the fields of weight one, and the operators `u₁^{ab}₍₀₎`, `a ≠ b`,
act on them as on the generators, then `eval u` is a homomorphism of vertex algebras. -/
theorem eval_isVertexHom (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) {u : ℕ → I → I → W}
    (H : MatrixOPE ε₁ ε₃ c u) : IsVertexHom (eval u : MatW1Inf I R ε₁ ε₃ c →ₗ[R] W) :=
  eval_isVertexHom_of_wtBound u fun Δ =>
    ((gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).pair H).spinTwoData.wtBound PointSeq.ordered_perm
      (genPair_saturated u hR hW) Δ

/-- The universal property for invertible `ε₃`. -/
theorem eval_isVertexHom_of_isUnit (hε : IsUnit ε₃) {u : ℕ → I → I → W} (H : MatrixOPE ε₁ ε₃ c u) :
    IsVertexHom (eval u : MatW1Inf I R ε₁ ε₃ c →ₗ[R] W) :=
  eval_isVertexHom (hε.isSMulRegular R) (hε.isSMulRegular W) H

/-- **Homomorphisms out of `W_{1+∞}` with matrix coefficients** correspond to the families of vectors with the operator
products `MatrixOPE ε₁ ε₃ c`, if multiplication by `ε₃` is injective on `R` and on `W`. -/
def homEquiv (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) :
    VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c) W ≃ {u : ℕ → I → I → W // MatrixOPE ε₁ ε₃ c u} where
  toFun f := ⟨fun s a b => f (gen ε₁ ε₃ c s a b), gen_matrixOPE.map (isVertexHom_of_hom f)⟩
  invFun u := (eval_isVertexHom hR hW u.2).toHom
  left_inv f := hom_ext fun s a b => eval_gen (fun s a b => f (gen ε₁ ε₃ c s a b)) s a b
  right_inv u := Subtype.ext (funext fun s => funext fun a => funext fun b => eval_gen u.1 s a b)

end MatW1Inf

end RectangularW
