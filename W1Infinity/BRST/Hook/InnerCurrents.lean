module

public import VertexAlgebraTools.GeneralLinear.GradingsFromWeights
public import W1Infinity.BRST.Hook.Reduction

/-!
# The currents of `𝔤𝔩(M|L)` in the affine algebra of `𝔭`

The rows of `I`, `M` even and `L` odd ones, belong to the column `q`. So the matrix units `E_ab`, `a, b ∈ I`, have the
degree zero, and the hatted currents `Ê_ab` are generators of the affine algebra of `𝔭` (`innerCurr p q Ψ (a, b)`).
They are currents of `𝔤𝔩(M|L)` of the level `Ψ - 1`. This file contains their properties that are needed for the
relative BRST cohomology of `𝔤𝔩(M|L)`. All statements hold for every `Ψ`.

* `innerCurr_mem`: the currents `Ê_ab` are closed. In the formula for `Q Ê_rs` no term survives if both rows belong to
  `I`.
* `innerCurrents`: these currents in the form that is used for the BRST complex.
* `innerGraded`: the affine algebra of `𝔭` is graded by the conformal weights with finite dimensional weight spaces, the
  currents `Ê_ab` have the weight one, and the zero modes of the currents `Ê_aa` are diagonalizable with integral
  eigenvalues. The zero mode of `Ê_aa` multiplies `Ê_rs` by `δ_ar - δ_as` (`innerCurr_diag`).
* `inner_charged`: the parity of a vector is the parity of its eigenvalue for the zero mode of `∑_{p(a) odd} Ê_aa`. So
  the algebra `hookCoset p q Ψ` of the closed vectors that commute with the currents `Ê_ab` is even, and it is a vertex
  algebra in the sense of `VertexAlgebra`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (glForm glCurrents diagWt Graded)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The currents are closed -/

omit [Fintype I] [DecidableEq I] in
/-- The matrix units of `𝔤𝔩(M|L)` have the degree zero. -/
private theorem deg_inr (a b : I) : deg q ((.inr a : Row n I), (.inr b : Row n I)) = 0 := sub_self _

omit [Algebra ℚ K] in
/-- The current of `E_ab`, `a, b ∈ I`, is a generator of the affine algebra of `𝔭`. -/
private theorem innerCurr_eq_gen (x : I × I) :
    innerCurr p q Ψ x = Voa.gen (negOPE p q Ψ) ⟨(.inr x.1, .inr x.2), (deg_inr q x.1 x.2).le⟩ :=
  neg_eq_gen p q Ψ (z := (.inr x.1, .inr x.2)) _

/-- The image of the current of `E_ab` in the complex is the hatted current. -/
private theorem toComplex_innerCurr (x : I × I) :
    toComplex p q Ψ (innerCurr p q Ψ x) = hat p q Ψ (.inr x.1, .inr x.2) := by
  rw [innerCurr_eq_gen, toComplex, HasOPE.lift_gen]

/-- **The hatted currents of `𝔤𝔩(M|L)` are closed**: `Q Ê_ab = 0` for `a, b ∈ I`. -/
theorem Q_hat_inr (a b : I) : (hookMatter p q Ψ).Q (hat p q Ψ (.inr a, .inr b)) = 0 := by
  -- in each term of the formula for `Q Ê_rs` one factor vanishes, because `a` and `b` are in the same column
  have h1 : ∀ t : Row n I, ghostC p q Ψ t (.inr a) = 0 ∨ hatC p q Ψ t (.inr b) = 0 := fun t => by
    by_cases h : 0 < deg q (t, (.inr a : Row n I))
    · exact Or.inr (ite_eq_right (not_le.mpr h))
    · exact Or.inl (dite_eq_right h)
  have h2 : ∀ u : Row n I, ghostC p q Ψ (.inr b) u = 0 ∨ hatC p q Ψ (.inr a) u = 0 := fun u => by
    by_cases h : 0 < deg q ((.inr b : Row n I), u)
    · exact Or.inr (ite_eq_right (not_le.mpr h))
    · exact Or.inl (dite_eq_right h)
  have h3 : ghostC p q Ψ (.inr b) (.inr a) = 0 := dite_eq_right (not_lt.mpr (deg_inr q b a).le)
  have h4 : ∀ t : Row n I, character K ((.inr a : Row n I), t) = 0 := fun _ => rfl
  have h5 : ∀ t : Row n I, character K (t, (.inr b : Row n I)) = 0 := by rintro (_ | _) <;> rfl
  rw [Q_hat p q Ψ (deg_inr q a b).le, h3, map_zero, smul_zero, add_zero, Finset.sum_eq_zero fun t _ => ?_,
    Finset.sum_eq_zero fun u _ => ?_]
  · simp only [h4, h5, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, add_zero]
  · rcases h2 u with h | h
    · rw [h, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [h, map_zero, smul_zero]
  · rcases h1 t with h | h
    · rw [h, map_zero, LinearMap.zero_apply]
    · rw [h, map_zero]

/-- **The currents of `𝔤𝔩(M|L)` are closed vectors** of the affine algebra of `𝔭`. -/
theorem innerCurr_mem (x : I × I) : innerCurr p q Ψ x ∈ (hookClosed p q Ψ).carrier := by
  rw [mem_hookClosed, toComplex_innerCurr, Q_hat_inr]

/-! ### The grading -/

/-- The currents of `𝔤𝔩(M|L)` in the affine algebra of `𝔭`, for the BRST complex. Their level is `Ψ - 1`. -/
def innerCurrents : VertexAlgebraTools.AffineCurrents (glForm K p (Ψ - 1 - sdim K p) 1) (NegAlgebra p q Ψ) :=
  glCurrents (innerCurr_hasOPE p q Ψ)

/-- The zero mode of the current `Ê_aa` of `𝔤𝔩(M|L)` multiplies the generator `Ê_rs` by `δ_ar - δ_as`. -/
theorem innerCurr_diag (a : I) (x : Neg I q) : prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a)) (Voa.gen (negOPE p q Ψ) x) =
    (diagWt (.inr a : Row n I) x.1 : K) • Voa.gen (negOPE p q Ψ) x := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  have h := neg_zero p q Ψ (x := (.inr a, .inr a)) (y := (r, s)) (deg_inr q a a).le hx
  rw [Parity.add_self, Parity.koszulSign_even_left, one_smul] at h
  rw [← neg_eq_gen p q Ψ (z := (r, s)) hx]
  refine h.trans ?_
  by_cases h1 : (.inr a : Row n I) = r <;> by_cases h2 : s = .inr a
  · subst h1; subst h2; simp [diagWt]
  · subst h1; simp [diagWt, h2]
  · subst h2; simp [diagWt, h1]
  · simp [diagWt, h1, h2]

/-- **The affine algebra of `𝔭` is graded by the conformal weights**, with respect to the currents of `𝔤𝔩(M|L)`. -/
def innerGraded : Graded (innerCurrents p q Ψ) :=
  gradedOfHom (hookWeight p q Ψ) rfl (fun _ => Nat.mul_pos two_pos (Nat.add_pos_left one_pos _)) (VertexAlgHom.id _)
    Function.surjective_id (hookWeight p q Ψ).wtSpace (fun _ => (Submodule.map_id _).symm) _
    (fun x => by
      change innerCurr p q Ψ x ∈ _
      rw [innerCurr_eq_gen, Weight.mem_wtSpace, Weight.energy_gen]
      simp [hookWeight, col])
    (fun a x => diagWt (.inr a : Row n I) x.1) (innerCurr_diag p q Ψ)

/-! ### The charge that determines the parity -/

/-- **In the affine algebra of `𝔭` the parity of a vector is the parity of its charge**, that is of its eigenvalue for
the zero mode of `∑_{p(a) odd} Ê_aa`. -/
theorem inner_charged (v : NegAlgebra p q Ψ) :
    v ∈ Submodule.span K (chargedSet K (oddCharge (innerCurrents p q Ψ))) := by
  refine charged_of_generators (X := innerCurrents p q Ψ) (f := VertexAlgHom.id _) Function.surjective_id
    (fun a x => diagWt (.inr a : Row n I) x.1) (innerCurr_diag p q Ψ) (fun x => ?_) v
  -- the rows of the block are even, so they do not contribute
  have h : ∑ a, oddDeg (p a) * diagWt (.inr a : Row n I) x.1 = oddWt (rowParity p) x.1 := by
    rw [← sum_oddDeg_diagWt, Fintype.sum_sum_type]
    simp [rowParity, oddDeg]
  exact (congrArg intPar h).trans (intPar_oddWt _ x.1)

/-- **The algebra `hookCoset p q Ψ` is a vertex algebra**: it is even. -/
instance : VertexAlgebra K (hookCoset p q Ψ).carrier where
  odd_eq_zero v := Subtype.ext (commutant_even (inner_charged p q Ψ v.1) v.2.2)

end W1Infinity.BRST.Hook
