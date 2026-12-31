module

public import RectangularW.Super.ParameterChange

import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Identities in `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the matrix indices. This file collects general facts about the algebras
`MatW1Inf p R ε₁ ε₃ c` that are used to prove identities and to construct homomorphisms, as `RectangularW.Points` does
for even indices.

* `MatW1Inf.pointHom p L`: over the polynomial ring `ℚ[ε₁, ε₃, c]`, the homomorphism to the copies of the affine vertex
  superalgebra over `ℚ[ε₁, ε₁⁻¹, ε₃]` that puts `c = L/ε₁` and maps the generators to the normalized coefficients of the
  Miura operator with `L` factors. It preserves the parity (`MatW1Inf.pointHom_proj`). Together these homomorphisms are
  injective (`MatW1Inf.ext_of_points`). So an identity over the polynomial ring can be checked for the Miura operators.
* `MatW1Inf.eval_isVertexHom_of_univ`: homomorphisms for all parameters. Take a family with the operator products
  `MatrixOPE` over the polynomial ring, in a vertex superalgebra `W₀` where `ε₃` is not a zero divisor, and a
  homomorphism `W₀ → W` that is semilinear over a specialization of the parameters. The images of the family in `W` give
  a homomorphism from the algebra with the specialized parameters.
* `MatW1Inf.gen_wtBound`: over every commutative `ℚ`-algebra, the singular products of the generators are combinations
  of words of at most the expected weight. The words of bounded weight are combinations of basis vectors with the same
  bound (`MatW1Inf.wtSpan_gen`).
* `MatW1Inf.linearIndependent_word`: words without repeated odd letters are linearly independent for every choice of the
  order of the letters, over every commutative `ℚ`-algebra. The proof compares a word with the basis vector with the
  same letters. A change of the order of the letters multiplies a word by a sign and adds a combination of words for
  which the sum of the weights of the generators is smaller (`MatW1Inf.exists_sign_smul_word_sub_mem`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem eq_sum_basis (x : MatW1Inf p R ε₁ ε₃ c) : x = ∑ m ∈ x.coeff.support, x.coeff m • basis m := by
  have h := basis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  exact h.symm

/-- If multiplication by `r` is injective on `R`, it is injective on the algebra. -/
theorem isSMulRegular {r : R} (hr : IsSMulRegular R r) : IsSMulRegular (MatW1Inf p R ε₁ ε₃ c) r := fun _ _ h =>
  MatW1Inf.ext (Finsupp.ext fun m => hr (DFunLike.congr_fun (congrArg coeff h) m))

variable [DecidableEq I] [Fintype I]

/-! ### The points `c = L/ε₁` -/

variable (p) in
/-- The value at `c = L/ε₁`: the homomorphism that maps the generators to the normalized coefficients of the Miura
operator with `L` factors. -/
def pointHom (L : ℕ) :
    MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₛₗ[genPt L] AffineCopies p (GenRing.eps₃ * GenRing.inv) :=
  (PointSeq.ev L).comp (toPoints p)

/-- The value of a generator at `c = L/ε₁`. -/
@[simp] theorem pointHom_gen (L s : ℕ) (a b : I) : pointHom p L (gen p _ _ _ s a b) =
    normMiura p GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b := by
  rw [pointHom, LinearMap.comp_apply, toPoints_gen, PointSeq.ev_gen]

/-- The value of a basis vector at `c = L/ε₁`. -/
theorem pointHom_basis (L : ℕ) (m : MatMonomial p) : pointHom p L (basis m) =
    scaledWord p (GenRing.eps₃ * GenRing.inv) GenRing.eps₁ L m.1 := by
  rw [pointHom, LinearMap.comp_apply, toPoints, eval_basis, PointSeq.ev_word]

/-- **An identity over the polynomial ring of the parameters** can be checked at the points `c = L/ε₁`. -/
theorem ext_of_points {x y : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c}
    (h : ∀ L, pointHom p L x = pointHom p L y) : x = y := toPoints_injective p (PointSeq.ext h)

variable [Nontrivial I]

/-- The value at `c = L/ε₁` is a homomorphism of vertex superalgebras. -/
theorem pointHom_isVertexHom (L : ℕ) : IsVertexHom (pointHom p L) :=
  (PointSeq.ev_isVertexHom L).comp (toPoints_isVertexHom p)

/-- The value at `c = L/ε₁` preserves the parity. -/
theorem pointHom_proj (L : ℕ) (q : Parity) (x : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c) :
    pointHom p L (proj (𝕜 := MatPar) q x) = proj (𝕜 := GenRing) q (pointHom p L x) :=
  congrArg (PointSeq.ev L) (toPoints_proj p q x)

/-! ### Homomorphisms for all parameters -/

/-- **Homomorphisms for all parameters.** Let `u` be a family with the operator products `MatrixOPE` over the
polynomial ring `ℚ[ε₁, ε₃, c]`, in a vertex superalgebra `W₀` on which `ε₃` is not a zero divisor, and let `ψ : W₀ → W`
be a homomorphism that is semilinear over the specialization of the parameters. Then there is a homomorphism
`MatW1Inf p R ε₁ ε₃ c → W` that maps the generators to the vectors `ψ (uₛ^{ab})`. If `ψ` preserves the parity, then so
does this homomorphism, by `MatW1Inf.eval_proj`. -/
theorem eval_isVertexHom_of_univ {W₀ W : Type*} [AddCommGroup W₀] [Module MatPar W₀] [VertexSuperAlgebra MatPar W₀]
    [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (hW₀ : IsSMulRegular W₀ MatPar.e₃) {u : ℕ → I → I → W₀}
    (H : MatrixOPE p MatPar.e₁ MatPar.e₃ MatPar.c u) {ψ : W₀ →ₛₗ[matParHom ε₁ ε₃ c] W} (hψ : IsVertexHom ψ) :
    IsVertexHom (eval (fun s a b => ψ (u s a b)) : MatW1Inf p R ε₁ ε₃ c →ₗ[R] W) := by
  have h := eval_isVertexHom_of_map
    (φ := ψ.comp (eval u : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₗ[MatPar] W₀))
    (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)
    (hψ.comp (eval_isVertexHom MatPar.isSMulRegular_e₃ hW₀ H))
  simpa only [LinearMap.comp_apply, eval_gen] using h

/-! ### Closure over every base ring -/

/-- **The singular products of the generators are combinations of words**, for all parameters in every commutative
`ℚ`-algebra. -/
theorem gen_wtBound (Δ : ℕ) : WtBound R (matGen (gen p ε₁ ε₃ c)) matWt Δ := by
  refine ⟨fun _ => Nat.succ_pos _, fun i j n hij => ?_⟩
  -- the statement holds for the sequences, hence over the polynomial ring, and a change of the parameters preserves it
  have h1 := (PointSeq.gen_wtBound (p := p) Δ).pole i j n hij
  rw [show matGen (PointSeq.gen p) = fun i => toPoints p (matGen (gen p _ _ _) i) from
    funext fun i => (toPoints_gen p _ _ _).symm, ← (toPoints_isVertexHom p).map_prod] at h1
  have hf := map_isVertexHom (p := p) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c)
  have h2 := map_mem_wtSpan hf (mem_wtSpan_of_map (toPoints_isVertexHom p) (toPoints_injective p) h1)
  simp only [hf.map_prod, matGen, map_gen] at h2
  exact h2

/-! ### Words in any order -/

/-- The words of bounded weight in the generators span the same space as the basis vectors with the same bounds for the
weight and for the sum of the weights of the generators. -/
theorem wtSpan_gen (w : ℤ) (d : ℕ) : wtSpan R (matGen (gen p ε₁ ε₃ c)) matWt w d =
    Submodule.span R (basis '' {m : MatMonomial p | (wordWt matWt (ordered m.1) : ℤ) ≤ w ∧
      listDeg matWt (ordered m.1) ≤ d}) := by
  have h : eval (gen p ε₁ ε₃ c) = (.id : MatW1Inf p R ε₁ ε₃ c →ₗ[R] _) := basis.ext fun m =>
    (eval_basis _ m).trans (basis_eq_modeWord m).symm
  refine (le_antisymm ((gen_wtBound d).le_oddNodup (par := matPar p) (fun i => gen_homog i.1 i.2.1 i.2.2) ordered_perm
    le_rfl) (oddNodupSpan_le ordered_perm)).trans ?_
  rw [oddNodupSpan_eq_map ε₁ ε₃ c, h, Submodule.map_id]

/-- **A word in any order of the letters.** If no odd letter is repeated in a word, then the word is equal, up to a sign
`κ`, to the basis vector with the same letters plus a combination of basis vectors for which the sum of the weights of
the generators is smaller. -/
theorem exists_sign_smul_word_sub_mem (l : List (MatLetter I)) (hl : OddNodup (matPar p) (l : Multiset (MatLetter I))) :
    ∃ κ : R, κ * κ = 1 ∧ κ • modeWord R (matGen (gen p ε₁ ε₃ c)) l - basis ⟨l, hl⟩ ∈ Submodule.span R
      ((basis : Module.Basis _ R (MatW1Inf p R ε₁ ε₃ c)) '' {m | listDeg matWt (ordered m.1) < listDeg matWt l}) := by
  rcases l with _ | ⟨x, l⟩
  · refine ⟨1, one_mul 1, ?_⟩
    rw [one_smul, modeWord_nil, vac_eq_basis, show (⟨_, hl⟩ : MatMonomial p) = MatMonomial.empty from rfl, sub_self]
    exact zero_mem _
  · obtain ⟨κ, hκ, -, h⟩ := (gen_wtBound (p := p) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) _).perm_of_homogeneous
      (par := matPar p) (fun i => gen_homog i.1 i.2.1 i.2.2) (ordered_perm (x :: l)) le_rfl
    have h1 : 0 < listDeg matWt (x :: l) := by rw [listDeg_cons, matWt]; omega
    rw [wtSpan_gen, listDeg_perm matWt (ordered_perm (x :: l))] at h
    refine ⟨κ, hκ, ?_⟩
    rw [basis_eq_modeWord, ← neg_sub]
    refine neg_mem (Submodule.span_mono (Set.image_mono ?_) h)
    exact fun m hm => hm.2.trans_lt (Nat.sub_one_lt_of_lt h1)

/-- **Words without repeated odd letters are linearly independent** for every choice of the order of the letters, for
all parameters in every commutative `ℚ`-algebra. -/
theorem linearIndependent_word {κ : Type*} (l : κ → List (MatLetter I))
    (hl : Function.Injective fun k => (l k : Multiset (MatLetter I)))
    (hodd : ∀ k, OddNodup (matPar p) (l k : Multiset (MatLetter I))) :
    LinearIndependent R fun k => (modeWord R (matGen (gen p ε₁ ε₃ c)) (l k) : MatW1Inf p R ε₁ ε₃ c) := by
  choose x hx h using fun k => exists_sign_smul_word_sub_mem (R := R) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (l k) (hodd k)
  let m (k : κ) : MatMonomial p := ⟨l k, hodd k⟩
  have hm : Function.Injective m := fun _ _ e => hl (congrArg Subtype.val e)
  -- the words with signs in the place of the basis vectors with the same letters: a unitriangular change of the basis
  have h1 : LinearIndependent R (Function.extend m
      (fun k => x k • modeWord R (matGen (gen p ε₁ ε₃ c)) (l k)) basis) :=
    linearIndependent_of_sub_mem (fun m => listDeg matWt (ordered m.1)) basis.linearIndependent fun m' => by
      by_cases h' : ∃ k, m k = m'
      · obtain ⟨k, rfl⟩ := h'
        rw [hm.extend_apply, listDeg_perm matWt (ordered_perm (l k))]
        exact h k
      · rw [Function.extend_apply' _ _ _ h', sub_self]
        exact zero_mem _
  convert (h1.comp m hm).units_smul fun k => ⟨x k, x k, hx k, hx k⟩ using 1
  funext k
  change _ = x k • Function.extend m _ basis (m k)
  rw [hm.extend_apply, smul_smul, hx, one_smul]

end MatW1Inf

end RectangularW.Super
