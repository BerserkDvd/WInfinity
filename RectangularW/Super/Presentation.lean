module

public import RectangularW.Super.Definition
public import VertexAlgebraTools.Constructions.Generators

import VertexAlgebraTools.Constructions.GeneratedImages

/-!
# The universal property of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the matrix indices, let `W` be a vertex superalgebra over `R`, and let `u = (uₛ^{ab})` be a
family of vectors of `W`. The linear map `MatW1Inf.eval u` maps every ordered word without repeated odd letters in the
generators of `MatW1Inf p R ε₁ ε₃ c` to the same word in the `uₛ^{ab}`.

**Theorem** (`MatW1Inf.eval_isVertexHom`). Let multiplication by `ε₃` be injective on `R` and on `W`, for example let
`ε₃` be invertible, and let there be at least two matrix indices. Suppose that the `uₛ^{ab}` have the parities
`|a| + |b|` and the operator products `MatrixOPE p ε₁ ε₃ c`, that is, the products of the fields of weight one with all
fields and the products `u₁^{ab}₍₀₎uₛ` with `a ≠ b`. Then `eval u` preserves the vacuum and all products. It also
preserves the parity (`MatW1Inf.eval_proj`), so it is a homomorphism of vertex superalgebras (`MatW1Inf.evalHom`). It is
the only one that maps the generators to the `uₛ^{ab}` (`MatW1Inf.hom_ext`). So the homomorphisms
`MatW1Inf p R ε₁ ε₃ c → W` are the same as such families (`MatW1Inf.homEquiv`).

*Proof.* As for even indices (`RectangularW.Presentation`). The closure theorem `SpinTwoData.wtBound` applies to the
pairs of the generators and the `uₛ^{ab}` in the direct product of the two algebras. So the span of the words in
the pairs is closed under all products, and it is spanned by the ordered words without repeated odd letters. Since these
words in the generators are a basis, the span is the graph of `eval u`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

section Pair

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {I : Type*} [DecidableEq I] {p : I → Parity} {ε₁ ε₃ c : R}
  {u : ℕ → I → I → V} {u' : ℕ → I → I → W}

/-- Two families with the operator products `MatrixOPE p ε₁ ε₃ c` give one in the product of the vertex
superalgebras. -/
theorem MatrixOPE.pair (H : MatrixOPE p ε₁ ε₃ c u) (H' : MatrixOPE p ε₁ ε₃ c u') :
    MatrixOPE p ε₁ ε₃ c fun s a b => (u s a b, u' s a b) where
  homog s a b := Prod.ext (H.homog s a b) (H'.homog s a b)
  one_zero s a b a' b' := Prod.ext (H.one_zero s a b a' b') (H'.one_zero s a b a' b')
  one_succ r n a b a' b' := Prod.ext (H.one_succ r n a b a' b') (H'.one_succ r n a b a' b')
  one_top s a b a' b' := Prod.ext (H.one_top s a b a' b') (H'.one_top s a b a' b')
  one_gt h a b a' b' := Prod.ext (H.one_gt h a b a' b') (H'.one_gt h a b a' b')
  two_zero a b hab s a' b' := by
    have h (f : ℕ → R) (a b a' b' : I) : tail f (ε₁ * c) (fun s a b => (u s a b, u' s a b)) s a b a' b' =
        (tail f (ε₁ * c) u s a b a' b', tail f (ε₁ * c) u' s a b a' b') :=
      Prod.ext (map_tail (isVertexHom_fst R V W) _ _ _ _ _ _ _ _) (map_tail (isVertexHom_snd R V W) _ _ _ _ _ _ _ _)
    rw [h, h]
    exact Prod.ext (H.two_zero a b hab s a' b') (H'.two_zero a b hab s a' b')

end Pair

namespace MatW1Inf

variable {I : Type*} {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R} {W : Type*}
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The linear map that maps the ordered words without repeated odd letters in the generators to the same words in the
vectors `uₛ^{ab}`. -/
def eval (u : ℕ → I → I → W) : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W :=
  basis.constr R fun m => modeWord R (matGen u) (ordered m.1)

/-- The image of a basis vector. -/
theorem eval_basis (u : ℕ → I → I → W) (m : MatMonomial p) :
    eval u (basis m : MatW1Inf p R ε₁ ε₃ c) = modeWord R (matGen u) (ordered m.1) := Module.Basis.constr_basis _ _ _ _

/-- The image of a generator. -/
@[simp] theorem eval_gen (u : ℕ → I → I → W) (s : ℕ) (a b : I) : eval u (gen p ε₁ ε₃ c s a b) = u s a b := by
  rw [gen, eval_basis, MatMonomial.single, ordered, Multiset.toList_singleton, modeWord_cons, modeWord_nil,
    Nat.cast_zero, sub_zero, prod_vac_neg_one]
  rfl

/-- A linear combination of ordered words in the vectors `uₛ^{ab}`. -/
theorem eval_eq_linearCombination (u : ℕ → I → I → W) (x : MatW1Inf p R ε₁ ε₃ c) :
    eval u x = Finsupp.linearCombination R (fun m => modeWord R (matGen u) (ordered m.1)) x.coeff := by
  rw [eval, Module.Basis.constr_apply, Finsupp.linearCombination_apply]; rfl

/-- Let the vectors `uₛ^{ab}` have the parities `|a| + |b|`, and let all their singular products be combinations of
words. Then the image of `eval u` is the span of all words in the derivatives of these vectors. -/
theorem range_eval {u : ℕ → I → I → W} (hu : ∀ s a b, proj (𝕜 := R) (p a + p b) (u s a b) = u s a b)
    (hb : ∀ Δ, WtBound R (matGen u) matWt Δ) :
    LinearMap.range (eval u : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) = allWords R (matGen u) :=
  (basis.constr_range R).trans (WtBound.span_oddNodup hb (fun i => hu i.1 i.2.1 i.2.2) coe_ordered)

variable (ε₁ ε₃ c) in
/-- The span of the ordered words of bounded weight without repeated odd letters in the vectors `uₛ^{ab}` is the image
under `eval u` of the span of the corresponding basis vectors. -/
theorem oddNodupSpan_eq_map (u : ℕ → I → I → W) (w : ℤ) (d : ℕ) :
    oddNodupSpan R (matPar p) (matGen u) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d =
      (Submodule.span R (basis '' {m : MatMonomial p | (wordWt matWt (ordered m.1) : ℤ) ≤ w ∧
        listDeg matWt (ordered m.1) ≤ d})).map (eval u : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) := by
  rw [oddNodupSpan_eq_span_image coe_ordered, Submodule.map_span, ← Set.image_comp]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨m, ⟨h, hm⟩, rfl⟩
    exact ⟨⟨m, h⟩, hm, eval_basis u _⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.1, ⟨m.2, hm⟩, (eval_basis u m).symm⟩

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- If the vectors `uₛ^{ab}` have the parities `|a| + |b|`, then `eval u` preserves the parity. -/
theorem eval_proj {u : ℕ → I → I → W} (hu : ∀ s a b, proj (𝕜 := R) (p a + p b) (u s a b) = u s a b) (q : Parity)
    (x : MatW1Inf p R ε₁ ε₃ c) : eval u (proj (𝕜 := R) q x) = proj (𝕜 := R) q (eval u x) := by
  rw [proj_eq]
  exact map_parityProj (φ := (eval u).comp coeffLinear.symm.toLinearMap) (fun m => by
    change proj (𝕜 := R) (monParity m) (eval u (basis m)) = eval u (basis m)
    rw [eval_basis]
    exact proj_modeWord (fun i => hu i.1 i.2.1 i.2.2) _) q x.coeff

variable (p ε₁ ε₃ c) in
/-- **Strong generation.** Every vector is a combination of words in the generators. -/
theorem allWords_gen : allWords R (matGen (gen p ε₁ ε₃ c)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨ordered m.1, (basis_eq_modeWord m).symm⟩

variable (p ε₁ ε₃ c) in
/-- The generators `uₛ^{ab}` generate `W_{1+∞}` with matrix coefficients as a vertex superalgebra. -/
theorem vertexClosure_gen : vertexClosure R (Set.range (matGen (gen p ε₁ ε₃ c))) = ⊤ :=
  vertexClosure_eq_top (allWords_gen p ε₁ ε₃ c)

/-- A homomorphism is determined by the images of the generators. -/
theorem isVertexHom_ext {S : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} {W : Type*} [AddCommGroup W] [Module S W]
    [VertexSuperAlgebra S W] {φ χ : MatW1Inf p R ε₁ ε₃ c →ₛₗ[σ] W} (hφ : IsVertexHom φ) (hχ : IsVertexHom χ)
    (h : ∀ s a b, φ (gen p ε₁ ε₃ c s a b) = χ (gen p ε₁ ε₃ c s a b)) : φ = χ :=
  hφ.ext_of_words hχ (allWords_gen p ε₁ ε₃ c) fun i => h i.1 i.2.1 i.2.2

/-- Homomorphisms of vertex superalgebras are determined by the images of the generators. -/
theorem hom_ext {f g : VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c) W}
    (h : ∀ s a b, f (gen p ε₁ ε₃ c s a b) = g (gen p ε₁ ε₃ c s a b)) : f = g :=
  VertexAlgHom.ext fun x => LinearMap.congr_fun (isVertexHom_ext (isVertexHom_of_hom f) (isVertexHom_of_hom g) h) x

/-! ### The graph of the evaluation map -/

section Graph

variable (p ε₁ ε₃ c) in
/-- The generators, paired with the vectors `uₛ^{ab}`. -/
def genPair (u : ℕ → I → I → W) (s : ℕ) (a b : I) : MatW1Inf p R ε₁ ε₃ c × W := (gen p ε₁ ε₃ c s a b, u s a b)

/-- The evaluation at the pairs maps a vector `x` to the point `(x, eval u x)` of the graph of `eval u`. -/
theorem eval_genPair (u : ℕ → I → I → W) (x : MatW1Inf p R ε₁ ε₃ c) :
    eval (genPair p ε₁ ε₃ c u) x = (x, eval u x) := by
  refine LinearMap.congr_fun (g := LinearMap.id.prod (eval u)) (basis.ext fun m => ?_) x
  rw [eval_basis]
  exact (modeWord_pair _ _ _).trans (Prod.ext (basis_eq_modeWord m).symm (eval_basis u m).symm)

variable {u : ℕ → I → I → W}

/-- Let the `uₛ^{ab}` have the parities `|a| + |b|`, and let all singular products of the pairs of the generators and
the `uₛ^{ab}` be combinations of words. Then `eval u` preserves the vacuum and all products. -/
theorem eval_isVertexHom_of_wtBound (hu : ∀ s a b, proj (𝕜 := R) (p a + p b) (u s a b) = u s a b)
    (hb : ∀ Δ, WtBound R (matGen (genPair p ε₁ ε₃ c u)) matWt Δ) :
    IsVertexHom (eval u : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) where
  map_vac := by rw [vac_eq_basis, eval_basis, MatMonomial.empty, ordered, Multiset.toList_zero, modeWord_nil]
  map_prod n x y := by
    have hg (s a b) : proj (𝕜 := R) (p a + p b) (genPair p ε₁ ε₃ c u s a b) = genPair p ε₁ ε₃ c u s a b :=
      Prod.ext (gen_homog s a b) (hu s a b)
    -- the words in the pairs span the graph of `eval u`
    have h (x : MatW1Inf p R ε₁ ε₃ c) : (x, eval u x) ∈ allWords R (matGen (genPair p ε₁ ε₃ c u)) := by
      rw [← eval_genPair, ← range_eval hg hb]
      exact ⟨x, rfl⟩
    have h1 := WtBound.allWords_prod_mem_of_homogeneous hb (fun i => ⟨_, hg i.1 i.2.1 i.2.2⟩) (h x) (h y) n
    rw [← range_eval (ε₁ := ε₁) (ε₃ := ε₃) (c := c) hg hb] at h1
    obtain ⟨z, hz⟩ := h1
    rw [eval_genPair] at hz
    obtain rfl : z = prod (𝕜 := R) n x y := congrArg Prod.fst hz
    exact congrArg Prod.snd hz

/-- Let multiplication by `ε₃` be injective on `R` and on `W`. If `ε₃ z` is a combination of ordered words without
repeated odd letters in the pairs, then `z` is one. -/
theorem genPair_saturated (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) (w : ℤ) (d : ℕ)
    (z : MatW1Inf p R ε₁ ε₃ c × W) (hz : ε₃ • z ∈ oddNodupSpan R (matPar p) (matGen (genPair p ε₁ ε₃ c u)) matWt
      (fun l => ordered (l : Multiset (MatLetter I))) w d) :
    z ∈ oddNodupSpan R (matPar p) (matGen (genPair p ε₁ ε₃ c u)) matWt
      (fun l => ordered (l : Multiset (MatLetter I))) w d := by
  rw [oddNodupSpan_eq_map ε₁ ε₃ c] at hz ⊢
  obtain ⟨x, hx, hxz⟩ := hz
  rw [eval_genPair] at hxz
  obtain rfl : x = ε₃ • z.1 := congrArg Prod.fst hxz
  -- the coordinates of `z.1` vanish where those of `ε₃ z.1` vanish
  refine ⟨z.1, (basis.mem_span_image).mpr fun m hm => (basis.mem_span_image).mp hx ?_, ?_⟩
  · rw [Finset.mem_coe, Finsupp.mem_support_iff] at hm ⊢
    exact fun h => hm (hR (h.trans (smul_zero ε₃).symm))
  · rw [eval_genPair]
    refine Prod.ext rfl (hW ?_)
    exact (map_smul (eval u) ε₃ z.1).symm.trans (congrArg Prod.snd hxz)

end Graph

/-! ### The universal property -/

/-- **The universal property.** Let multiplication by `ε₃` be injective on `R` and on `W`. If the vectors `uₛ^{ab}` have
the parities `|a| + |b|` and the operator products of the generators with the fields of weight one, and the operators
`u₁^{ab}₍₀₎`, `a ≠ b`, act on them as on the generators, then `eval u` preserves the vacuum and all products. -/
theorem eval_isVertexHom (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) {u : ℕ → I → I → W}
    (H : MatrixOPE p ε₁ ε₃ c u) : IsVertexHom (eval u : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) :=
  eval_isVertexHom_of_wtBound H.homog
    ((gen_matrixOPE.pair H).spinTwoData.wtBound ordered_perm (genPair_saturated hR hW))

/-- The universal property for invertible `ε₃`. -/
theorem eval_isVertexHom_of_isUnit (hε : IsUnit ε₃) {u : ℕ → I → I → W} (H : MatrixOPE p ε₁ ε₃ c u) :
    IsVertexHom (eval u : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) :=
  eval_isVertexHom (hε.isSMulRegular R) (hε.isSMulRegular W) H

/-- **The homomorphism of vertex superalgebras** that maps the generators to the vectors `uₛ^{ab}`, if these have the
operator products `MatrixOPE p ε₁ ε₃ c` and multiplication by `ε₃` is injective on `R` and on `W`. -/
def evalHom (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) {u : ℕ → I → I → W} (H : MatrixOPE p ε₁ ε₃ c u) :
    VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c) W :=
  (eval_isVertexHom hR hW H).toSuperHom (eval_proj H.homog)

/-- The homomorphism `evalHom` maps the generators to the vectors `uₛ^{ab}`. -/
@[simp] theorem evalHom_gen (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) {u : ℕ → I → I → W}
    (H : MatrixOPE p ε₁ ε₃ c u) (s : ℕ) (a b : I) : evalHom hR hW H (gen p ε₁ ε₃ c s a b) = u s a b := eval_gen u s a b

/-- **Homomorphisms out of `W_{1+∞}` with matrix coefficients** correspond to the families of vectors with the operator
products `MatrixOPE p ε₁ ε₃ c`, if multiplication by `ε₃` is injective on `R` and on `W`. -/
def homEquiv (hR : IsSMulRegular R ε₃) (hW : IsSMulRegular W ε₃) :
    VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c) W ≃ {u : ℕ → I → I → W // MatrixOPE p ε₁ ε₃ c u} where
  toFun f := ⟨fun s a b => f (gen p ε₁ ε₃ c s a b), gen_matrixOPE.map (isVertexHom_of_hom f) f.map_proj⟩
  invFun u := evalHom hR hW u.2
  left_inv _ := hom_ext fun s a b => evalHom_gen hR hW _ s a b
  right_inv u := Subtype.ext (funext fun s => funext fun a => funext fun b => evalHom_gen hR hW u.2 s a b)

end MatW1Inf

end RectangularW.Super
