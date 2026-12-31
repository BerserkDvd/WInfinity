module

public import RectangularW.Super.Presentation

import RectangularW.Super.Points

/-!
# Change of the index set of the matrices for even and odd indices

Let `J` and `I` be finite sets with at least two elements, let `q` and `p` be the parities of their elements, and let
`ι : J ↪ I` be an injective map that preserves the parities, `p (ι j) = q j`. The formulas for the operator products
`MatrixOPE p ε₁ ε₃ c` contain no sum over matrix indices, and the numbers of the even and of the odd indices do not
occur in them. The sign `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` depends only on the parities of the three indices,
so `σ(ι(a),ι(b),ι(c)) = σ(a,b,c)`. Hence, as for even indices (`RectangularW.IndexMap`), the submatrices with the rows
and the columns in the image of `ι` have the same operator products (`MatrixOPE.comp`). This gives homomorphisms between
the algebras for different index sets and the same parameters `ε₁`, `ε₃`, `c`, for all parameters in every commutative
`ℚ`-algebra `R`.

* `MatW1Inf.indexMap ι`: the homomorphism `MatW1Inf q R ε₁ ε₃ c → MatW1Inf p R ε₁ ε₃ c` that maps the generators
  `uₛ^{ab}` to `uₛ^{ι(a)ι(b)}`.
* `MatW1Inf.indexMap_injective`: it is injective.
* `MatW1Inf.indexMap_refl`, `MatW1Inf.indexMap_trans`: the identity and the composition of embeddings.
  `MatW1Inf.indexEquiv`: a bijection of the index sets that preserves the parities gives an isomorphism. So, up to
  isomorphism, the algebra depends only on the numbers `K₁` and `K₂` of the even and of the odd indices.
* `MatW1Inf.range_indexMap`: the image is spanned by the words without repeated odd letters in the letters
  `((s, a, b), r)` with `a` and `b` in the image of `ι`, for every choice of the order of the letters.

For example, if there are at least two even indices, they give the algebra for `𝔤𝔩(K₁)` as a subalgebra of the algebra
for `𝔤𝔩(K₁|K₂)`. One even and one odd index give the algebra for `𝔤𝔩(1|1)`. The parameter `ε₂ = -(K₁ - K₂)ε₁ - ε₃` is in
general different for the two algebras. It is the same if `ι` leaves out as many even as odd indices.

The file also contains the basis of words without repeated odd letters for every choice of the order of the letters
(`MatW1Inf.wordBasis`).

*Proof.* As for even indices: over the polynomial ring `ℚ[ε₁, ε₃, c]` the homomorphism exists by the universal property,
and the specialization of the parameters gives it for all parameters. It maps words to words in the renamed letters. The
new letters have the same parities, so no odd letter is repeated in the new words, and different monomials remain
different. The words that belong to different monomials are linearly independent. So the homomorphism is injective.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

/-! ### Submatrices -/

/-- **Submatrices.** If the matrices `uₛ` with indices in `I` have the operator products `MatrixOPE p ε₁ ε₃ c`, then the
matrices with the entries `uₛ^{ι(a)ι(b)}`, `a, b ∈ J`, have the operator products `MatrixOPE q ε₁ ε₃ c`, for every
embedding `ι : J ↪ I` that maps the parities `q` to the parities `p`. -/
theorem MatrixOPE.comp {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    {I J : Type*} [DecidableEq I] [DecidableEq J] {p : I → Parity} {q : J → Parity} {ε₁ ε₃ c : R} {u : ℕ → I → I → V}
    (H : MatrixOPE p ε₁ ε₃ c u) (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) :
    MatrixOPE q ε₁ ε₃ c fun s a b => u s (ι a) (ι b) := by
  have hd (a b : J) : dl R (ι a) (ι b) = dl R a b := by simp only [dl, ι.apply_eq_iff_eq]
  have hσ (a b c : J) : triSign R p (ι a) (ι b) (ι c) = triSign R q a b c := by simp only [triSign, hι]
  constructor
  · intro s a b
    rw [← hι, ← hι, H.homog]
  · intro s a b a' b'
    simpa only [hd, hσ] using H.one_zero s (ι a) (ι b) (ι a') (ι b')
  · intro r n a b a' b'
    simpa only [hd, hσ] using H.one_succ r n (ι a) (ι b) (ι a') (ι b')
  · intro s a b a' b'
    simpa only [hd, hσ] using H.one_top s (ι a) (ι b) (ι a') (ι b')
  · exact fun h a b a' b' => H.one_gt h (ι a) (ι b) (ι a') (ι b')
  · intro a b hab s a' b'
    have h := H.two_zero (ι a) (ι b) (ι.injective.ne hab) s (ι a') (ι b')
    simp only [hd, hσ] at h
    exact h

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R]
  {ε₁ ε₃ c : R}

/-! ### Bases of words -/

section Words

variable (can : Multiset (MatLetter I) → List (MatLetter I)) (hcan : ∀ m, (can m : Multiset (MatLetter I)) = m)

include hcan in
/-- The words without repeated odd letters and with a chosen order of the letters span the algebra. -/
theorem span_word : Submodule.span R (Set.range fun m : MatMonomial p =>
    (modeWord R (matGen (gen p ε₁ ε₃ c)) (can m.1) : MatW1Inf p R ε₁ ε₃ c)) = ⊤ :=
  (WtBound.span_oddNodup gen_wtBound (fun i => gen_homog i.1 i.2.1 i.2.2) hcan).trans (allWords_gen p ε₁ ε₃ c)

/-- **The basis of words** without repeated odd letters for a choice of the order of the letters: `can m` is a list of
the letters of the multiset `m`. -/
def wordBasis : Module.Basis (MatMonomial p) R (MatW1Inf p R ε₁ ε₃ c) :=
  Module.Basis.mk (v := fun m => modeWord R (matGen (gen p ε₁ ε₃ c)) (can m.1))
    (by
      have h1 (m m' : MatMonomial p) (h : (can m.1 : Multiset (MatLetter I)) = can m'.1) : m = m' :=
        Subtype.ext (by simpa only [hcan] using h)
      exact linearIndependent_word (fun m : MatMonomial p => can m.1) h1 fun m => (hcan m.1).symm ▸ m.2)
    (by exact (span_word can hcan).ge)

/-- The basis vector of `m` is the word with the letters of `m` in the chosen order. -/
@[simp] theorem wordBasis_apply (m : MatMonomial p) :
    (wordBasis can hcan m : MatW1Inf p R ε₁ ε₃ c) = modeWord R (matGen (gen p ε₁ ε₃ c)) (can m.1) :=
  Module.Basis.mk_apply _ _ m

/-- For the order `ordered` of the letters, the basis of words is `MatW1Inf.basis`. -/
theorem wordBasis_ordered : wordBasis ordered coe_ordered = (basis : Module.Basis _ R (MatW1Inf p R ε₁ ε₃ c)) :=
  Module.Basis.eq_of_apply_eq fun m => (wordBasis_apply _ _ m).trans (basis_eq_modeWord m).symm

/-- The words in the letters with changed matrix indices are linearly independent, if the changes of the row indices
and of the column indices are injective and preserve the parities of the matrix entries. -/
theorem linearIndependent_word_mapLetter {J : Type*} {q : J → Parity} {f g : J → I} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ a b, p (f a) + p (g b) = q a + q b)
    (can : Multiset (MatLetter J) → List (MatLetter J)) (hcan : ∀ m, (can m : Multiset (MatLetter J)) = m) :
    LinearIndependent R fun m : MatMonomial q =>
      (modeWord R (matGen (gen p ε₁ ε₃ c)) ((can m.1).map (mapLetter f g)) : MatW1Inf p R ε₁ ε₃ c) := by
  have hinj := mapLetter_injective hf hg
  have h (m : MatMonomial q) : ((can m.1).map (mapLetter f g) : Multiset (MatLetter I)) = m.1.map (mapLetter f g) := by
    rw [← Multiset.map_coe, hcan]
  have h1 (m m' : MatMonomial q) (e : ((can m.1).map (mapLetter f g) : Multiset (MatLetter I)) =
      (can m'.1).map (mapLetter f g)) : m = m' := by
    rw [h, h] at e
    exact Subtype.ext (Multiset.map_injective hinj e)
  have h2 (m : MatMonomial q) : OddNodup (matPar p) (m.1.map (mapLetter f g)) :=
    (oddNodup_map_iff (par := matPar q) hinj fun x => hfg x.1.2.1 x.1.2.2).mpr m.2
  exact linearIndependent_word (fun m : MatMonomial q => (can m.1).map (mapLetter f g)) h1 fun m => (h m).symm ▸ h2 m

end Words

/-! ### The homomorphism for an embedding of the index sets -/

section IndexMap

variable {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] {q : J → Parity}

/-- The evaluation at the submatrix with the indices in the image of `ι` preserves the vacuum and all products. -/
theorem eval_comp_isVertexHom (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) : IsVertexHom
    (eval (fun s a b => gen p ε₁ ε₃ c s (ι a) (ι b)) : MatW1Inf q R ε₁ ε₃ c →ₗ[R] MatW1Inf p R ε₁ ε₃ c) := by
  have h := eval_isVertexHom_of_univ (isSMulRegular MatPar.isSMulRegular_e₃) (gen_matrixOPE.comp ι hι)
    (map_isVertexHom (p := p) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c))
  simpa only [map_gen] using h

/-- **Change of the index set.** An embedding `ι : J ↪ I` of the index sets that preserves the parities gives a
homomorphism of vertex superalgebras from the algebra for `J` to the algebra for `I` with the same parameters. It maps
the generator `uₛ^{ab}` to `uₛ^{ι(a)ι(b)}`. For `q = p ∘ ι` the proof of the condition on the parities is
`fun _ => rfl`. -/
def indexMap (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) : VertexAlgHom R (MatW1Inf q R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₃ c) :=
  (eval_comp_isVertexHom ι hι).toSuperHom (eval_proj (gen_matrixOPE.comp ι hι).homog)

/-- The images of the generators. -/
@[simp] theorem indexMap_gen (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) (s : ℕ) (a b : J) :
    indexMap ι hι (gen q ε₁ ε₃ c s a b) = gen p ε₁ ε₃ c s (ι a) (ι b) := eval_gen _ s a b

/-- The image of a word is the word in the letters with the indices `ι(a)`, `ι(b)`. -/
theorem indexMap_word (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) (l : List (MatLetter J)) :
    indexMap ι hι (modeWord R (matGen (gen q ε₁ ε₃ c)) l) =
      modeWord R (matGen (gen p ε₁ ε₃ c)) (l.map (mapLetter ι ι)) := by
  rw [modeWord_mapLetter]
  refine ((isVertexHom_of_hom (indexMap ι hι)).map_modeWord _ l).trans ?_
  exact congrArg (fun g => modeWord R g l) (funext fun i => indexMap_gen ι hι _ _ _)

/-- **The homomorphism `indexMap ι` is injective**, for all parameters. -/
theorem indexMap_injective (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) :
    Function.Injective (indexMap ι hι : VertexAlgHom R (MatW1Inf q R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₃ c)) := by
  have h := linearIndependent_word_mapLetter (p := p) (q := q) (R := R) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) ι.injective
    ι.injective (fun a b => by rw [hι, hι]) ordered coe_ordered
  simp only [modeWord_mapLetter] at h
  intro x y hxy
  refine MatW1Inf.ext (h ?_)
  exact (eval_eq_linearCombination _ x).symm.trans (hxy.trans (eval_eq_linearCombination _ y))

/-- The identity of the index set gives the identity. -/
theorem indexMap_refl : (indexMap (Function.Embedding.refl I) (fun _ => rfl) :
    VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₃ c)) = VertexAlgHom.id _ :=
  hom_ext fun s a b => indexMap_gen _ _ s a b

/-- The composition of two embeddings of index sets gives the composition of the homomorphisms. -/
theorem indexMap_trans {H : Type*} [DecidableEq H] [Fintype H] [Nontrivial H] {p' : H → Parity} (ι : J ↪ I)
    (hι : ∀ j, p (ι j) = q j) (κ : I ↪ H) (hκ : ∀ i, p' (κ i) = p i) :
    (indexMap (ι.trans κ) (fun j => (hκ (ι j)).trans (hι j)) :
      VertexAlgHom R (MatW1Inf q R ε₁ ε₃ c) (MatW1Inf p' R ε₁ ε₃ c)) = (indexMap κ hκ).comp (indexMap ι hι) :=
  hom_ext fun s a b => (indexMap_gen _ _ s a b).trans
    ((congrArg (indexMap κ hκ) (indexMap_gen ι hι s a b)).trans (indexMap_gen κ hκ s (ι a) (ι b))).symm

/-- Embeddings that are inverse to each other give homomorphisms that are inverse to each other. -/
theorem indexMap_indexMap {ι : J ↪ I} (hι : ∀ j, p (ι j) = q j) {κ : I ↪ J} (hκ : ∀ i, q (κ i) = p i)
    (h : ∀ a, κ (ι a) = a) (x : MatW1Inf q R ε₁ ε₃ c) : indexMap κ hκ (indexMap ι hι x) = x := by
  have h' := indexMap_trans (R := R) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) ι hι κ hκ
  simp only [show ι.trans κ = .refl J from DFunLike.ext _ _ h, indexMap_refl] at h'
  exact (DFunLike.congr_fun h' x).symm

/-- **A bijection of the index sets** that preserves the parities gives an isomorphism of the algebras with the same
parameters. So, up to isomorphism, the algebra depends only on the numbers of the even and of the odd indices. -/
def indexEquiv (e : J ≃ I) (he : ∀ j, p (e j) = q j) :
    VertexAlgEquiv R (MatW1Inf q R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₃ c) :=
  VertexAlgEquiv.ofHoms (indexMap e.toEmbedding he)
    (indexMap e.symm.toEmbedding fun i => (he (e.symm i)).symm.trans (congrArg p (e.apply_symm_apply i)))
    (indexMap_indexMap _ _ e.symm_apply_apply) (indexMap_indexMap _ _ e.apply_symm_apply)

/-- The images of the generators under the isomorphism. -/
@[simp] theorem indexEquiv_gen (e : J ≃ I) (he : ∀ j, p (e j) = q j) (s : ℕ) (a b : J) :
    indexEquiv e he (gen q ε₁ ε₃ c s a b) = gen p ε₁ ε₃ c s (e a) (e b) := indexMap_gen e.toEmbedding he s a b

/-- The isomorphism preserves the parity. -/
theorem indexEquiv_proj (e : J ≃ I) (he : ∀ j, p (e j) = q j) (r : Parity) (x : MatW1Inf q R ε₁ ε₃ c) :
    (indexEquiv e he (proj (𝕜 := R) r x) : MatW1Inf p R ε₁ ε₃ c) = proj (𝕜 := R) r (indexEquiv e he x) :=
  (indexMap e.toEmbedding he).map_proj r x

/-- **The image of `indexMap ι`** is spanned by the words without repeated odd letters in the letters `((s, a, b), r)`
with `a` and `b` in the image of `ι`, for every choice of the order of the letters. So the operator products do not
depend on the size of the matrices, and the algebra for `J` is the subalgebra of the algebra for `I` generated by the
matrix entries with both indices in `J`. -/
theorem range_indexMap (ι : J ↪ I) (hι : ∀ j, p (ι j) = q j) (can : Multiset (MatLetter I) → List (MatLetter I))
    (hcan : ∀ m, (can m : Multiset (MatLetter I)) = m) :
    LinearMap.range (indexMap ι hι : VertexAlgHom R (MatW1Inf q R ε₁ ε₃ c) (MatW1Inf p R ε₁ ε₃ c)).toLinearMap =
      Submodule.span R (wordBasis can hcan '' {m | m.1 ∈ blockMonomials (Set.range ι) (Set.range ι)}) := by
  -- the corresponding order of the letters for the index set `J`
  have h (m : Multiset (MatLetter J)) :
      ∃ l : List (MatLetter J), l.map (mapLetter ι ι) = can (m.map (mapLetter ι ι)) := by
    refine (Set.range_list_map (mapLetter ι ι)).ge fun y hy => ?_
    rw [← Multiset.mem_coe, hcan, Multiset.mem_map] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact ⟨z, hz⟩
  choose can' h' using h
  have hinj := mapLetter_injective ι.injective ι.injective
  have hcan' (m : Multiset (MatLetter J)) : (can' m : Multiset (MatLetter J)) = m :=
    Multiset.map_injective hinj (by rw [Multiset.map_coe, h', hcan])
  have hodd (m : Multiset (MatLetter J)) : OddNodup (matPar p) (m.map (mapLetter ι ι)) ↔ OddNodup (matPar q) m :=
    oddNodup_map_iff hinj fun x => by simp only [matPar, mapLetter, hι]
  have hw (m : MatMonomial q) : indexMap ι hι (modeWord R (matGen (gen q ε₁ ε₃ c)) (can' m.1)) =
      wordBasis can hcan ⟨m.1.map (mapLetter ι ι), (hodd m.1).mpr m.2⟩ := by
    rw [indexMap_word, h', wordBasis_apply]
  rw [LinearMap.range_eq_map, ← span_word can' hcan', Submodule.map_span, ← Set.range_comp, ← range_map_mapLetter]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨m.1, rfl⟩, (hw m).symm⟩
  · rintro _ ⟨⟨_, hm'⟩, ⟨m, rfl⟩, rfl⟩
    exact ⟨⟨m, (hodd m).mp hm'⟩, hw _⟩

end IndexMap

end MatW1Inf

end RectangularW.Super
