module

public import W1Infinity.BRST.Embedding
public import W1Infinity.BRST.Hook.Fields
public import W1Infinity.BRST.Hook.Reduction
public import W1Infinity.BRST.LineOperators.Relabel.GlReindexing

import W1Infinity.BRST.Hook.ColumnTriples
import W1Infinity.BRST.LineOperators.Columns.CurrentFields
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# One additional row: the free field realization of the currents and of `J`, `T`, `V`

For `N = M + 1` there is no Drinfeld–Sokolov reduction. In the notation of the hook-type reduction this is the case of
one column (`n = 1`): the affine algebra of `𝔭` is the affine algebra `V^Ψ(𝔤𝔩(1+M|L))`. This file contains its free
field realization. The free boson that occurs in it is described as the case `M = L = 0` of the same objects, so that
the first factor of the realization is again the algebra of a reduction.

* `isReindexing_oneColumn`: for one column the affine algebra of `𝔭` has the generators and the operator products of
  `V^Ψ(𝔤𝔩(1+M|L))`.
* `hookField_one_column`: for one column the fields `J`, `T`, `V` of the reduction are the fields of the coset of
  `𝔤𝔩(M|L)` in `𝔤𝔩(1+M|L)`. For `M = L = 0` and `Ψ ≠ 0, 1` they are the fields of one free boson (`hookField_boson`).
* `rowHom p p₀ Ψ`: **the free field realization**, a homomorphism

      V^Ψ(𝔤𝔩(1+M|L)) → V^Ψ(𝔤𝔩(1)) ⊗ (V^Ψ(𝔤𝔩(M|L)) ⊗ Sb).

  Here `p` are the parities of the indices of `𝔤𝔩(M|L)`, and the set of indices with the parities `p₀` is empty. Let
  `h` be the current of `𝔤𝔩(1)`, `A_ab` the currents of `𝔤𝔩(M|L)`, and `x_a`, `y_a` the free pairs. The images of the
  currents are given by `freeCurrent`: `E_oo ↦ h - ∑ y_b x_b`, `E_ao ↦ y_a`, `E_ab ↦ A_ab + y_a x_b`, where `o` is the
  additional index, and `E_oa ↦ h x_a + …`. So the currents of `𝔤𝔩(M|L)` are mapped to the total currents of the matter
  algebra (`rowHom_innerCurr`).
* `rowHom_hookField`: **the images of `J`, `T`, `V`** are given by the coproduct formula of `W_{1+∞}` for the fields
  `J`, `T`, `V` of one free boson and of the coset for `N = M`, if `Ψ ≠ 0, 1`. The formula for arbitrary free fields is
  `blockTriple_freeCurrent`.

*Proof.* The images of `J`, `T`, `V` were calculated in `oneJ'_freeCurrent`, `oneT'_freeCurrent`, `oneV'_freeCurrent`.
It remains to compare the coefficients with those of the coproduct formula. The theorem `exists_embedding` contains the
same formulas, but not the images of the currents `E_oo` and `E_ao`, which are needed for modules.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit OneCalc
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### The algebra for one column -/

section OneColumn

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)

omit [Fintype I] [DecidableEq I] in
/-- For one column all matrix units have the degree zero. -/
theorem deg_one_column (x : Row 1 I × Row 1 I) : deg (0 : Fin 1) x = 0 := by
  rw [deg, Subsingleton.elim (col (0 : Fin 1) x.1) (col (0 : Fin 1) x.2), sub_self]

omit [Fintype I] [DecidableEq I] in
/-- For one column there are no matrix units of positive degree. -/
theorem isEmpty_pos_one_column (q : Fin 1) : IsEmpty (Pos I q) := by
  obtain rfl := Subsingleton.elim 0 q
  exact ⟨fun x => (x.2.trans_eq (deg_one_column x.1)).false⟩

variable (I) in
/-- For one column the matrix units of degree `≤ 0` are all matrix units. -/
def negEquiv : Neg I (0 : Fin 1) ≃ Row 1 I × Row 1 I := Equiv.subtypeUnivEquiv fun x => (deg_one_column x).le

omit [Algebra ℚ K] in
/-- **For one column the affine algebra of `𝔭` is the affine algebra `V^Ψ(𝔤𝔩(1+M|L))`.** -/
theorem isReindexing_oneColumn : IsReindexing (negOPE p (0 : Fin 1) Ψ)
    (glOPE (rowParity (n := 1) p) (Ψ - sdim K (rowParity (n := 1) p)) 1) (negEquiv I) where
  par _ := rfl
  lin _ _ _ := rfl
  simple _ _ := rfl
  double x y := by
    have h : columnDim (K := K) p (0 : Fin 1) (col 0 x.1.1) = sdim K (rowParity (n := 1) p) := by
      rw [columnDim, ite_eq_left (Subsingleton.elim _ _), sdim, sdim, Fintype.sum_sum_type, Fin.sum_univ_one]
      exact congrArg (· + _) (sgn_even K).symm
    change columnForm p 0 Ψ x.1 y.1 = _
    rw [columnForm, ite_eq_left ⟨deg_one_column _, deg_one_column _, Subsingleton.elim _ _⟩, h]
    exact congrArg (fun c : K => (Ψ - sdim K (rowParity (n := 1) p)) * strForm (rowParity (n := 1) p) x.1 y.1 + c)
      (one_mul _).symm

/-- **For one column the fields `J`, `T`, `V` of the reduction** are the fields of the coset of `𝔤𝔩(M|L)` in
`𝔤𝔩(1+M|L)`. -/
theorem hookField_one_column : hookField p (0 : Fin 1) Ψ = blockTriple p Ψ (blockCurr p (0 : Fin 1) Ψ) := by
  have h1 : ∀ i, entC p (0 : Fin 1) Ψ (i + 1) i = 0 := fun i => dite_eq_right (by omega)
  have h2 : ∀ i, entC p (0 : Fin 1) Ψ (i + 2) i = 0 := fun i => dite_eq_right (by omega)
  have h3 : ∀ a, entR p (0 : Fin 1) Ψ 1 a = 0 := fun a => dite_eq_right (by omega)
  have hT : liftT p (0 : Fin 1) Ψ = 0 := by simp [liftT, h1]
  have hV : liftV p (0 : Fin 1) Ψ = 0 := by simp [liftV, h1, h2, h3]
  have hc : columnsTriple p (0 : Fin 1) Ψ 1 = blockTriple p Ψ (blockCurr p (0 : Fin 1) Ψ) := by
    funext i
    change join _ _ _ (tripleOf p (0 : Fin 1) Ψ (neg p 0 Ψ) 0) 0 i = _
    rw [tripleOf, ite_eq_left (show (0 : ℕ) = ((0 : Fin 1) : ℕ) from rfl)]
    fin_cases i <;> simp [join] <;> rfl
  rw [hookField, hT, hV, hc]
  funext i
  fin_cases i <;> simp

/-- **For one column without rows of `I`** and `Ψ ≠ 0, 1` the fields `J`, `T`, `V` are those of one free boson: they are
`j`, `(Ψ/2) jj` and `(Ψ²/3) jjj` for `j = -h/Ψ`, where `h = Ê_oo` is the only current. -/
theorem hookField_boson [IsEmpty I] (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    hookField p (0 : Fin 1) Ψ = boson Ψ (-Ψ⁻¹ • neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) :=
  (hookField_one_column p Ψ).trans (blockTriple_of_isEmpty Ψ h0 h1 p _)

/-- For one column without rows of `I` the current `h = Ê_oo` has the operator product `h(z)h(w) ~ Ψ/(z-w)²`. -/
theorem neg_hasOPE_of_isEmpty [IsEmpty I] : HasOPE (heisOPE fun _ : Unit => Ψ)
    fun _ => neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0) where
  homog _ := neg_homog p (0 : Fin 1) Ψ (.inl 0) (.inl 0)
  zero _ _ := by
    refine (neg_zero p (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le (deg_one_column (.inl 0, .inl 0)).le).trans ?_
    change _ = Finsupp.linearCombination K _ 0 + (0 : K) • _
    rw [map_zero, zero_smul, add_zero, show rowParity p (Sum.inl (0 : Fin 1)) = Parity.even from rfl]
    simp
  one _ _ := by
    refine (neg_one p (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le (deg_one_column (.inl 0, .inl 0)).le).trans
      (congrArg (· • _) ?_)
    have h : columnDim (K := K) p (0 : Fin 1) (col 0 (.inl 0 : Row 1 I)) = 1 := by
      rw [columnDim, ite_eq_left (Subsingleton.elim _ _), sdim, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [columnForm, ite_eq_left ⟨deg_one_column _, deg_one_column _, rfl⟩, h]
    simp [strForm, strace, rowParity, heisOPE, sgn_even]
  ge_two _ _ _ hm := neg_ge_two p (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le
    (deg_one_column (.inl 0, .inl 0)).le hm

end OneColumn

/-! ### The fields `J`, `T`, `V` for the free fields -/

section Triple

variable {I : Type*} [Fintype I] {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (p : I → Parity)

/-- The fields `J`, `T`, `V` of the coset for `N = M`, formed with currents `A` and pairs `ψ`. -/
def matterTriple (Ψ : K) (A : I × I → W) (ψ : I ⊕ I → W) : Fin 3 → W :=
  ![(Ψ * (Ψ - 1))⁻¹ • matterJ' K Ψ A ψ, (2 * (Ψ * (Ψ - 1)))⁻¹ • matterT' K p Ψ A ψ,
    (6 * (Ψ * (Ψ - 1)))⁻¹ • matterV' K p Ψ A ψ]

/-- A homomorphism maps the fields for currents and pairs to the fields for their images. -/
theorem map_matterTriple {W' : Type*} [AddCommGroup W'] [Module K W'] [VertexSuperAlgebra K W']
    (f : VertexAlgHom K W W') (Ψ : K) (A : I × I → W) (ψ : I ⊕ I → W) (j : Fin 3) :
    f (matterTriple p Ψ A ψ j) = matterTriple p Ψ (fun x => f (A x)) (fun a => f (ψ a)) j := by
  fin_cases j
  · exact (map_smul f _ _).trans (congrArg _ (map_matterJ' f Ψ A ψ))
  · exact (map_smul f _ _).trans (congrArg _ (map_matterT' f p Ψ A ψ))
  · exact (map_smul f _ _).trans (congrArg _ (map_matterV' f p Ψ A ψ))

variable {p} [DecidableEq I] {Ψ : K} {h : W} {A : I × I → W} {ψ : I ⊕ I → W}

/-- **The fields `J`, `T`, `V` for the free field realization of `𝔤𝔩(1+M|L)`** are for `Ψ ≠ 0, 1` the sum, in the sense
of the coproduct formula, of the fields of the free boson `-h/Ψ` and of the fields of the coset for `N = M`. -/
theorem blockTriple_freeCurrent (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (H : FreeFields p Ψ h A ψ) :
    blockTriple p Ψ (freeCurrent p Ψ h A ψ) = join (-(Ψ * (Ψ - 1))) Ψ⁻¹ (-(sdim K p) / (Ψ * (Ψ - 1)))
      (boson Ψ (-Ψ⁻¹ • h)) (matterTriple p Ψ A ψ) := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have : CharZero K := algebraRat.charZero K
  have e2 : oneHalf K = 1 / 2 := by rw [oneHalf, map_div₀, map_one, map_ofNat]
  have e3 : algebraMap ℚ K (1 / 3) = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  have e12 : algebraMap ℚ K (1 / 12) = 1 / 12 := by rw [map_div₀, map_one, map_ofNat]
  funext i
  fin_cases i
  · simp only [blockTriple, join, boson, matterTriple, oneJ'_freeCurrent H, Fin.zero_eta, Matrix.cons_val]
    match_scalars <;> field_simp
  · simp only [blockTriple, join, boson, matterTriple, oneT'_freeCurrent H, Fin.mk_one, Matrix.cons_val, map_smul,
      LinearMap.smul_apply, e2]
    match_scalars <;> field_simp
  · simp only [blockTriple, join, boson, matterTriple, oneV'_freeCurrent H, Fin.reduceFinMk, Matrix.cons_val, map_smul,
      LinearMap.smul_apply, e2, e3, e12]
    match_scalars <;> field_simp <;> ring

end Triple

/-! ### The homomorphism -/

section Hom

variable (I : Type*)

/-- The rows for one column are the index `o` and the indices in `I`. -/
def rowOption : Row 1 I ≃ Option I where
  toFun := Sum.elim (fun _ => none) some
  invFun := blockRow 0
  left_inv := by
    rintro (i | a)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · rfl
  right_inv := by rintro (_ | a) <;> rfl

variable {I} {I₀ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] (p : I → Parity)
  (p₀ : I₀ → Parity) (Ψ : K)

/-- **The free fields for one additional row**: the current `h = Ê_oo` for one column without rows, and the currents
`A_ab` and the pairs `x_a`, `y_a` of the matter algebra of `𝔤𝔩(M|L)`. -/
theorem row_freeFields [IsEmpty I₀] : FreeFields (W := NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) p Ψ
    (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0) ⊗ₜ vac (𝕜 := K)) (fun x => vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x)
      fun a => vac (𝕜 := K) ⊗ₜ matterPair p Ψ a := by
  have h3 := ((neg_hasOPE_of_isEmpty p₀ Ψ).map (tensorInlHom (𝕜 := K) (W := Matter p Ψ))).sum
    ((matter_hasOPE p Ψ).map (tensorInrHom (𝕜 := K) (V := NegAlgebra p₀ (0 : Fin 1) Ψ))) fun a b n =>
      CosetInvariants.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _
  refine (congrArg (HasOPE _) (funext fun x => ?_)).mp h3
  rcases x with _ | _ | _ <;> rfl

/-- **The images of the currents of `𝔤𝔩(1+M|L)`**: the fields `freeCurrent`, formed with the free fields for one
additional row. -/
def rowCurr (x : Row 1 I × Row 1 I) : NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ :=
  freeCurrent p Ψ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0) ⊗ₜ vac (𝕜 := K)) (fun x => vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x)
    (fun a => vac (𝕜 := K) ⊗ₜ matterPair p Ψ a) (rowOption I x.1, rowOption I x.2)

variable [IsEmpty I₀]

/-- These fields have the operator products of the currents of `𝔤𝔩(1+M|L)` of the level `Ψ`. -/
theorem rowCurr_hasOPE :
    HasOPE (glOPE (rowParity (n := 1) p) (Ψ - sdim K (rowParity (n := 1) p)) 1) (rowCurr p p₀ Ψ) :=
  (isReindexing_level (rowOption I) (by rintro (i | a) <;> rfl) Ψ).hasOPE (freeCurrent_hasOPE (row_freeFields p p₀ Ψ))

/-- **The free field realization for one additional row**: the homomorphism from the affine algebra of `𝔤𝔩(1+M|L)` to
the tensor product of the affine algebra of `𝔤𝔩(1)` and of the matter algebra of `𝔤𝔩(M|L)`. -/
def rowHom : VertexAlgHom K (NegAlgebra p (0 : Fin 1) Ψ) (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) :=
  ((isReindexing_oneColumn p Ψ).hasOPE (rowCurr_hasOPE p p₀ Ψ)).lift

/-- The images of the currents. -/
theorem rowHom_neg (r s : Row 1 I) : rowHom p p₀ Ψ (neg p (0 : Fin 1) Ψ r s) = rowCurr p p₀ Ψ (r, s) := by
  rw [neg_eq_gen p (0 : Fin 1) Ψ (deg_one_column (r, s)).le]
  exact ((isReindexing_oneColumn p Ψ).hasOPE (rowCurr_hasOPE p p₀ Ψ)).lift_gen _

/-- **The images of the currents of `𝔤𝔩(M|L)`** are the total currents of the matter algebra. -/
theorem rowHom_innerCurr (x : I × I) :
    rowHom p p₀ Ψ (innerCurr p (0 : Fin 1) Ψ x) = vac (𝕜 := K) ⊗ₜ totalCurrent p Ψ x := by
  rw [innerCurr, rowHom_neg, totalCurrent_eq]
  refine Eq.trans ?_ (map_add (tensorInrHom (𝕜 := K) (V := NegAlgebra p₀ (0 : Fin 1) Ψ)) _ _).symm
  exact congrArg (_ + ·) ((tensorInrHom (𝕜 := K) (V := NegAlgebra p₀ (0 : Fin 1) Ψ)).map_prod (-1) _ _).symm

/-- **The images of the fields `J`, `T`, `V`** are for `Ψ ≠ 0, 1` the sum, in the sense of the coproduct formula, of the
fields for one column without rows of `I`, that is, of one free boson, and of the fields of the coset for `N = M`. -/
theorem rowHom_hookField (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin 3) : rowHom p p₀ Ψ (hookField p (0 : Fin 1) Ψ i) =
    join (-(Ψ * (Ψ - 1))) Ψ⁻¹ (-(sdim K p) / (Ψ * (Ψ - 1)))
      (fun j => tensorInlHom (𝕜 := K) (hookField p₀ (0 : Fin 1) Ψ j))
      (fun j => tensorInrHom (𝕜 := K) (![cosetJ p Ψ, cosetT p Ψ, cosetV p Ψ] j)) i := by
  have hF : (fun x : Option I × Option I => rowHom p p₀ Ψ (blockCurr p (0 : Fin 1) Ψ x)) =
      freeCurrent p Ψ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0) ⊗ₜ vac (𝕜 := K))
        (fun x => vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x) fun a => vac (𝕜 := K) ⊗ₜ matterPair p Ψ a := funext fun x => by
    rw [blockCurr, rowHom_neg]
    change freeCurrent p Ψ _ _ _ (rowOption I ((rowOption I).symm x.1), rowOption I ((rowOption I).symm x.2)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hookField_one_column, map_blockTriple, hF, blockTriple_freeCurrent h0 h1 (row_freeFields p p₀ Ψ)]
  refine congrArg₂ (fun t t' => join _ _ _ t t' i) (funext fun j => ?_) (funext fun j => ?_)
  · rw [hookField_boson p₀ Ψ h0 h1]
    refine Eq.trans ?_ (map_boson (isSemilinearHom_of_hom (tensorInlHom (𝕜 := K) (W := Matter p Ψ))) Ψ _ j).symm
    rw [RingHom.id_apply]
    exact congrArg (fun v => boson Ψ v j) (map_smul (tensorInlHom (𝕜 := K) (W := Matter p Ψ)) _ _).symm
  · exact (map_matterTriple p (tensorInrHom (𝕜 := K) (V := NegAlgebra p₀ (0 : Fin 1) Ψ)) Ψ (matterCurr p Ψ)
      (matterPair p Ψ) j).symm

end Hom

end W1Infinity.BRST.Hook
