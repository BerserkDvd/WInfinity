module

public import RectangularW.ParameterChange

/-!
# Identities in `W_{1+∞}` with matrix coefficients

This file collects general facts about the algebras `MatW1Inf I R ε₁ ε₃ c` that are used to prove identities and to
construct homomorphisms.

* `MatW1Inf.pointHom L`: over the polynomial ring `ℚ[ε₁, ε₃, c]`, the homomorphism to the copies of the affine vertex
  algebra over `ℚ[ε₁, ε₁⁻¹, ε₃]` that puts `c = L/ε₁` and maps the generators to the normalized coefficients of the
  Miura operator with `L` factors. Together these homomorphisms are injective (`MatW1Inf.ext_of_points`). So an
  identity over the polynomial ring can be checked for the Miura operators.
* `MatW1Inf.eval_isVertexHom_of_univ`: a family with the operator products `MatrixOPE` over the polynomial ring, in a
  vertex algebra where `ε₃` is not a zero divisor, gives homomorphisms for all parameters in all commutative
  `ℚ`-algebras, if the target is changed accordingly.
* `MatW1Inf.gen_wtBound`: over every commutative `ℚ`-algebra, the singular products of the generators are combinations
  of words of at most the expected weight. By `MatW1Inf.prod_mem_wt` the weight is exactly the expected one.
* `MatW1Inf.linearIndependent_word`: words are linearly independent for every choice of the order of the letters, over
  every commutative `ℚ`-algebra.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem eq_sum_basis (x : MatW1Inf I R ε₁ ε₃ c) : x = ∑ m ∈ x.coeff.support, x.coeff m • basis m := by
  have h := basis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  exact h.symm

/-- If multiplication by `r` is injective on `R`, it is injective on the algebra. -/
theorem isSMulRegular {r : R} (hr : IsSMulRegular R r) : IsSMulRegular (MatW1Inf I R ε₁ ε₃ c) r := fun _ _ h =>
  MatW1Inf.ext (Finsupp.ext fun m => hr (DFunLike.congr_fun (congrArg coeff h) m))

variable [DecidableEq I] [Fintype I]

/-! ### The points `c = L/ε₁` -/

/-- The value at `c = L/ε₁`: the homomorphism that maps the generators to the normalized coefficients of the Miura
operator with `L` factors. -/
def pointHom (I : Type*) [DecidableEq I] [Fintype I] (L : ℕ) :
    MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₛₗ[genPt L] AffineCopies I (GenRing.eps₃ * GenRing.inv) :=
  (PointSeq.ev L).comp (toPoints I)

/-- The value of a generator at `c = L/ε₁`. -/
@[simp] theorem pointHom_gen (L s : ℕ) (a b : I) : pointHom I L (gen _ _ _ s a b) =
    normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b := by
  rw [pointHom, LinearMap.comp_apply, toPoints_gen, PointSeq.ev_gen]

/-- The value of a basis vector at `c = L/ε₁`. -/
theorem pointHom_basis (L : ℕ) (m : MatMonomial I) : pointHom I L (basis m) =
    scaledWord (GenRing.eps₃ * GenRing.inv) GenRing.eps₁ L m := by
  rw [pointHom, LinearMap.comp_apply, toPoints, eval_basis, PointSeq.ev_word]

/-- **An identity over the polynomial ring of the parameters** can be checked at the points `c = L/ε₁`. -/
theorem ext_of_points {x y : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c}
    (h : ∀ L, pointHom I L x = pointHom I L y) : x = y := toPoints_injective I (PointSeq.ext h)

variable [Nontrivial I]

/-- The value at `c = L/ε₁` is a homomorphism of vertex algebras. -/
theorem pointHom_isVertexHom (L : ℕ) : IsVertexHom (pointHom I L) :=
  (PointSeq.ev_isVertexHom L).comp (toPoints_isVertexHom I)

/-! ### Homomorphisms for all parameters -/

/-- **Homomorphisms for all parameters.** Let `u` be a family with the operator products `MatrixOPE` over the
polynomial ring `ℚ[ε₁, ε₃, c]`, in a vertex algebra `W₀` on which `ε₃` is not a zero divisor, and let `ψ : W₀ → W` be
a homomorphism that is semilinear over the specialization of the parameters. Then there is a homomorphism
`MatW1Inf I R ε₁ ε₃ c → W` that maps the generators to the vectors `ψ (uₛ^{ab})`. -/
theorem eval_isVertexHom_of_univ {W₀ W : Type*} [AddCommGroup W₀] [Module MatPar W₀] [VertexAlgebra MatPar W₀]
    [AddCommGroup W] [Module R W] [VertexAlgebra R W] (hW₀ : IsSMulRegular W₀ MatPar.e₃) {u : ℕ → I → I → W₀}
    (H : MatrixOPE MatPar.e₁ MatPar.e₃ MatPar.c u) {ψ : W₀ →ₛₗ[matParHom ε₁ ε₃ c] W} (hψ : IsVertexHom ψ) :
    IsVertexHom (eval (fun s a b => ψ (u s a b)) : MatW1Inf I R ε₁ ε₃ c →ₗ[R] W) := by
  have h := eval_isVertexHom_of_map
    (φ := ψ.comp (eval u : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₗ[MatPar] W₀))
    (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)
    (hψ.comp (eval_isVertexHom MatPar.isSMulRegular_e₃ hW₀ H))
  simpa only [LinearMap.comp_apply, eval_gen] using h

/-! ### Closure over every base ring -/

/-- **The singular products of the generators are combinations of words**, for all parameters in every commutative
`ℚ`-algebra. -/
theorem gen_wtBound (Δ : ℕ) : WtBound R (matGen (gen (I := I) ε₁ ε₃ c)) matWt Δ := by
  refine ⟨fun _ => Nat.succ_pos _, fun i j n hij => ?_⟩
  have h1 := (PointSeq.gen_wtBound (I := I) Δ).pole i j n hij
  have h2 : matGen (PointSeq.gen (I := I)) = fun i => toPoints I (matGen (gen _ _ _) i) :=
    funext fun i => (toPoints_gen I _ _ _).symm
  rw [h2, ← (toPoints_isVertexHom I).map_prod] at h1
  have h3 := mem_wtSpan_of_map (toPoints_isVertexHom I) (toPoints_injective I) h1
  have hf := map_isVertexHom (I := I) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c)
  have h4 := map_mem_wtSpan hf h3
  have h5 : (fun i => map (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)
      (matGen (gen (I := I) MatPar.e₁ MatPar.e₃ MatPar.c) i)) = matGen (gen ε₁ ε₃ c) :=
    funext fun i => map_gen _ _ _ _ _ _ _
  rw [hf.map_prod, h5] at h4
  exact (congrArg₂ (fun x y => prod (𝕜 := R) (n : ℤ) x y ∈ wtSpan R (matGen (gen ε₁ ε₃ c)) matWt
    (matWt i + matWt j - n - 1) (matWt i + matWt j - 1)) (congrFun h5 i) (congrFun h5 j)).mp h4

/-! ### Words in any order -/

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
/-- The coordinates of a combination of ordered words of bounded weight. -/
theorem listDeg_le_of_mem_span {w : ℤ} {d : ℕ} {x : MatW1Inf I R ε₁ ε₃ c}
    (hx : x ∈ Submodule.span R {x | ∃ l : List (MatLetter I), (wordWt matWt l : ℤ) ≤ w ∧ listDeg matWt l ≤ d ∧
      x = basis (l : Multiset (MatLetter I))}) {m : MatMonomial I} (hm : x.coeff m ≠ 0) :
    listDeg matWt (ordered m) ≤ d := by
  induction hx using Submodule.span_induction with
  | zero => exact absurd rfl hm
  | mem x hx =>
    obtain ⟨l, -, hl, rfl⟩ := hx
    rw [coeff_basis] at hm
    have h : m = (l : Multiset (MatLetter I)) := by
      by_contra h
      exact hm (Finsupp.single_eq_of_ne h)
    rw [h, listDeg_perm matWt (PointSeq.ordered_perm l)]
    exact hl
  | add x y _ _ hx hy =>
    by_cases h : x.coeff m = 0
    · refine hy fun h' => hm ?_
      change x.coeff m + y.coeff m = 0
      rw [h, h', add_zero]
    · exact hx h
  | smul r x _ hx =>
    refine hx fun h => hm ?_
    change r * x.coeff m = 0
    rw [h, mul_zero]

/-- Two orders of the letters of a word: the coordinates agree at the monomials with at least the same sum of the
weights of the generators. -/
theorem coeff_word (l : List (MatLetter I)) {m : MatMonomial I} (hm : listDeg matWt l ≤ listDeg matWt (ordered m)) :
    (modeWord R (matGen (gen ε₁ ε₃ c)) l : MatW1Inf I R ε₁ ε₃ c).coeff m =
      Finsupp.single (l : Multiset (MatLetter I)) (1 : R) m := by
  cases l with
  | nil => rw [modeWord_nil, vac_eq_basis, coeff_basis]; rfl
  | cons p l =>
    have h1 := (gen_wtBound (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (listDeg matWt (p :: l))).perm
      (PointSeq.ordered_perm (p :: l)).symm le_rfl
    rw [← basis_eq_modeWord] at h1
    have h2 := (gen_wtBound (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (listDeg matWt (p :: l))).le_sorted
      PointSeq.ordered_perm (by omega) h1
    have h3 : listDeg matWt (p :: l) - 1 < listDeg matWt (p :: l) := by
      rw [listDeg_cons, matWt]; omega
    have h4 : (modeWord R (matGen (gen ε₁ ε₃ c)) (p :: l) - basis (↑(p :: l)) : MatW1Inf I R ε₁ ε₃ c).coeff m = 0 := by
      by_contra h
      have h5 := listDeg_le_of_mem_span (w := wordWt matWt (p :: l)) (d := listDeg matWt (p :: l) - 1)
        (Submodule.span_mono (by
          rintro _ ⟨l', hl, hl', rfl⟩
          exact ⟨l', hl, hl', (basis_eq_modeWord _).symm⟩) h2) h
      omega
    exact sub_eq_zero.mp h4

/-- **Words are linearly independent** for every choice of the order of the letters, for all parameters in every
commutative `ℚ`-algebra. -/
theorem linearIndependent_word {κ : Type*} (l : κ → List (MatLetter I))
    (hl : Function.Injective fun k => (l k : Multiset (MatLetter I))) :
    LinearIndependent R fun k => (modeWord R (matGen (gen ε₁ ε₃ c)) (l k) : MatW1Inf I R ε₁ ε₃ c) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg
  by_contra hne
  push Not at hne
  obtain ⟨k₀, hk₀, hgk⟩ := hne
  -- an index with a nonzero coefficient and the largest sum of weights
  obtain ⟨k, hk, hmax⟩ := (t.filter fun k => g k ≠ 0).exists_max_image (fun k => listDeg matWt (l k))
    ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hgk⟩⟩
  rw [Finset.mem_filter] at hk
  refine hk.2 ?_
  have h1 := congrArg (fun x : MatW1Inf I R ε₁ ε₃ c => coeffLinear x (l k : Multiset (MatLetter I))) hg
  simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single k] at h1
  · refine Eq.trans ?_ h1
    change g k = g k * (modeWord R (matGen (gen ε₁ ε₃ c)) (l k) : MatW1Inf I R ε₁ ε₃ c).coeff _
    rw [coeff_word (l k) (by rw [listDeg_perm matWt (PointSeq.ordered_perm (l k))]), Finsupp.single_eq_same, mul_one]
  · intro k' hk' hne
    by_cases h : g k' = 0
    · rw [h, zero_mul]
    · change g k' * (modeWord R (matGen (gen ε₁ ε₃ c)) (l k') : MatW1Inf I R ε₁ ε₃ c).coeff _ = 0
      rw [coeff_word (l k') (by
        rw [listDeg_perm matWt (PointSeq.ordered_perm (l k))]
        exact hmax k' (Finset.mem_filter.mpr ⟨hk', h⟩)), Finsupp.single_eq_of_ne fun e => hne (hl e).symm, mul_zero]
  · exact fun h => absurd hk.1 h

end MatW1Inf

end RectangularW
