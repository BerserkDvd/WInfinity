module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowFreeModes
public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineSubstitution

import Mathlib.Tactic.Abel

/-!
# The substitution of the creation operators by free letters, for a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with the weight basis `m_j`. The leading parts of the vectors of the affine
algebra of `𝔭` with the letters `m_j` are polynomials in the creation operators `Ê_x₍ₘ₎`, `x ∈ 𝔭`, and `m_j₍ₘ₎`
(`LettersPoly q Ψ ρ`). Let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`
(`LineFree K n p`). This file contains the substitution that replaces every operator `Ê_x₍ₘ₎` by its free letter
(`flowFree`), and by zero if there is no free letter.

* `flowOp K p g x m`, `flowTensorOp g τ x m`: the operators on `F` and on `τ ⊗ F` that belong to `Ê_x₍ₘ₎`. They are the
  multiplications by the free letter. On `τ ⊗ F` there is a sign for the exchange with the vectors of `τ`.
* `flowPoly q g Ψ ρ`: **the substitution, as a linear map** from the polynomials to `F × (ρ ⊗ F)`. The first component
  belongs to the terms without letters `m_j`, and the second one to the terms with exactly one such letter, in the mode
  `-1`. The other terms are mapped to zero.
* `flowPoly_zeroMode`: **the substitution commutes with the action of `𝔤𝔩(M|L)`**, which is given on the polynomials by
  the bracket with the currents of `𝔤𝔩(M|L)`.
* `flowWord`, `flowRankLT`: the image of a word and, for a finite basis `m_j`, the rank filtration on `ρ ⊗ F`.
* `flowPoly_energy`: **the substitution preserves the weights** of `FlowLetters`.

*Proofs.* The operators supercommute (`flowLetter_comm`), so they define a linear map on the polynomials. The other
statements follow from the corresponding properties of the free letters (`linComb_flowFree`, `flowFree_deg`) by
induction on the number of the letters. The file `LineSubstitution` contains the same construction without a flow. There
the letters do not depend on the modes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

/-! ### The operators of the free letters -/

section Operators

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {g : Fin n → ℕ}

variable (K p g) in
/-- **The operator on the free letters that belongs to the creation operator** `Ê_x₍ₘ₎`: the multiplication by its free
letter, and zero if there is no free letter. -/
def flowOp (x : Row n I × Row n I) (m : ℤ) : Module.End K (LineFree K n p) :=
  (flowFree g x m).elim 0 fun y => Voa.op _ y.1 y.2

variable (g) in
/-- **The operator on `τ ⊗ F` that belongs to the creation operator** `Ê_x₍ₘ₎`: the multiplication by its free letter,
with the sign for the exchange with the vectors of `τ`, and zero if there is no free letter. -/
def flowTensorOp (τ : GlRep K p J) (x : Row n I × Row n I) (m : ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  (flowFree g x m).elim 0 fun y => letterOp τ y.1 y.2

omit [DecidableEq I] in
/-- The value of the operator `flowOp`. -/
theorem flowOp_apply (x : Row n I × Row n I) (m : ℤ) (f : LineFree K n p) :
    flowOp K p g x m f = (flowFree g x m).elim 0 fun y => Voa.op _ y.1 y.2 f := by
  unfold flowOp; rcases flowFree g x m with _ | y <;> rfl

/-- The value of the operator `flowTensorOp`. -/
theorem flowTensorOp_apply (τ : GlRep K p J) (x : Row n I × Row n I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    flowTensorOp g τ x m z = (flowFree g x m).elim 0 fun y => letterOp τ y.1 y.2 z := by
  unfold flowTensorOp; rcases flowFree g x m with _ | y <;> rfl

omit [DecidableEq I] in
/-- The operators `flowOp` supercommute. -/
theorem flowOp_flowOp (x x' : Row n I × Row n I) (l m : ℤ) (f : LineFree K n p) :
    flowOp K p g x l (flowOp K p g x' m f) =
      Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p x'.1 + rowParity p x'.2) •
        flowOp K p g x' m (flowOp K p g x l f) := by
  simp only [flowOp_apply]
  rcases h : flowFree g x l with _ | y
  · rcases h' : flowFree g x' m with _ | y'
    · exact (smul_zero _).symm
    · exact ((smul_zero _).symm.trans (congrArg (_ • ·) (map_zero _).symm))
  · rcases h' : flowFree g x' m with _ | y'
    · exact (map_zero _).trans (smul_zero _).symm
    · rw [← (flowFree_spec (p := p) h).2, ← (flowFree_spec (p := p) h').2]
      exact comm_op_op _ _ _ _ _

/-- The operators `flowTensorOp` supercommute. -/
private theorem flowTensorOp_comm (τ : GlRep K p J) (x x' : Row n I × Row n I) (l m : ℤ)
    (z : (J →₀ K) ⊗[K] LineFree K n p) : flowTensorOp g τ x l (flowTensorOp g τ x' m z) =
      Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p x'.1 + rowParity p x'.2) •
        flowTensorOp g τ x' m (flowTensorOp g τ x l z) := by
  simp only [flowTensorOp_apply]
  rcases h : flowFree g x l with _ | y
  · rcases h' : flowFree g x' m with _ | y'
    · exact (smul_zero _).symm
    · exact ((smul_zero _).symm.trans (congrArg (_ • ·) (map_zero _).symm))
  · rcases h' : flowFree g x' m with _ | y'
    · exact (map_zero _).trans (smul_zero _).symm
    · rw [← (flowFree_spec (p := p) h).2, ← (flowFree_spec (p := p) h').2]
      change letterOp τ y.1 y.2 (letterOp τ y'.1 y'.2 z) = _ • letterOp τ y'.1 y'.2 (letterOp τ y.1 y.2 z)
      induction z using TensorProduct.inductionOn with
      | add z z' h h' => simp only [map_add, h, h', smul_add]
      | tmul u f =>
        rw [letterOp_tmul, letterOp_tmul, letterOp_tmul, letterOp_tmul, comm_op_op, τ.signOp_signOp, τ.signOp_signOp,
          TensorProduct.tmul_smul, Parity.add_comm (linePar n p y.1)]

/-- **The action of `𝔤𝔩(M|L)` on the operators `flowOp`** is given by the bracket. -/
private theorem lineDer_flowOp [Fintype I] {q : Fin n} (Ψ : K) {x : I × I} {X : Neg I q}
    (hX : X.1 = (.inr x.1, .inr x.2)) (y : Neg I q) (m : ℤ) (f : LineFree K n p) :
    lineDer K n p x (flowOp K p g y.1 m f) =
      Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1.1 + rowParity p y.1.2) •
          flowOp K p g y.1 m (lineDer K n p x f) +
        Finsupp.linearCombination K (fun c : Neg I q => flowOp K p g c.1 m f) ((negOPE p q Ψ).lin X y) := by
  simp only [flowOp_apply]
  rw [linComb_flowFree Ψ _ hX]
  rcases h : flowFree g y.1 m with _ | w
  · rw [Option.elim_none, Option.elim_none, Option.elim_none, map_zero, smul_zero, add_zero]
  · rw [← (flowFree_spec (p := p) h).2]
    exact lineDer_op K n p x _ _ _

/-- **The action of `𝔤𝔩(M|L)` on the operators `flowTensorOp`** is given by the bracket. -/
private theorem lineOp_flowTensorOp [Fintype I] {q : Fin n} (Ψ : K) (τ : GlRep K p J) {x : I × I} {X : Neg I q}
    (hX : X.1 = (.inr x.1, .inr x.2)) (y : Neg I q) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n τ x (flowTensorOp g τ y.1 m z) =
      Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1.1 + rowParity p y.1.2) •
          flowTensorOp g τ y.1 m (lineOp n τ x z) +
        Finsupp.linearCombination K (fun c : Neg I q => flowTensorOp g τ c.1 m z) ((negOPE p q Ψ).lin X y) := by
  simp only [flowTensorOp_apply]
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl (linComb_flowFree (M := (J →₀ K) ⊗[K] LineFree K n p) Ψ
    (fun y => letterOp τ y.1 y.2 z) hX y m).symm)
  rcases h : flowFree g y.1 m with _ | w
  · rw [Option.elim_none, Option.elim_none, Option.elim_none, map_zero, smul_zero, add_zero]
  · rw [← (flowFree_spec (p := p) h).2]
    exact lineOp_letterOp τ x _ _ _

variable {q : Fin n} (hg : IsFlowShape q g)
include hg

omit [DecidableEq I] in
/-- **The operators `flowOp` have definite weights**: the operator that belongs to `Ê_rs₍ₘ₎` raises the weight by
`Γ_r - Γ_s - m`, where `Γ_r` are the numbers `rowGap`. -/
private theorem flowDeg_flowOp (x : Row n I × Row n I) (m : ℤ) (f : LineFree K n p) :
    degOp (commOPE_isDegree (flowFreeDeg I g q)) (flowOp K p g x m f) =
      ((rowGap I g x.1 - rowGap I g x.2 - m : ℤ) : K) • flowOp K p g x m f +
        flowOp K p g x m (degOp (commOPE_isDegree (flowFreeDeg I g q)) f) := by
  simp only [flowOp_apply]
  rcases h : flowFree g x m with _ | w
  · rw [Option.elim_none, Option.elim_none, map_zero, smul_zero, add_zero]
  · rw [← flowFree_deg hg h]
    exact degOp_op _ _ _ _

/-- **The operators `flowTensorOp` have definite weights**: the operator that belongs to `Ê_rs₍ₘ₎` raises the weight by
`Γ_r - Γ_s - m`, where `Γ_r` are the numbers `rowGap`. -/
private theorem flowFreeEnergy_flowTensorOp (τ : GlRep K p J) (k : J → ℤ) (x : Row n I × Row n I) (m : ℤ)
    (z : (J →₀ K) ⊗[K] LineFree K n p) : flowFreeEnergy p g q k (flowTensorOp g τ x m z) =
      ((rowGap I g x.1 - rowGap I g x.2 - m : ℤ) : K) • flowTensorOp g τ x m z +
        flowTensorOp g τ x m (flowFreeEnergy p g q k z) := by
  simp only [flowTensorOp_apply]
  rcases h : flowFree g x m with _ | w
  · rw [Option.elim_none, Option.elim_none, map_zero, smul_zero, add_zero]
  · rw [← flowFree_deg hg h]
    simp only [Option.elim_some]
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, h, h', smul_add]; abel
    | tmul u f =>
      rw [flowFreeEnergy, modeEnergy_tmul, map_add, letterOp_tmul, letterOp_tmul, letterOp_tmul, modeEnergy_tmul,
        wtOp_signOp, degOp_op, TensorProduct.tmul_add, TensorProduct.tmul_smul]
      abel

end Operators

/-! ### The substitution as a linear map on the polynomials -/

section Substitution

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

section Definition

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The operators of the substitution** on the pairs `(f, z)` in `F × (ρ ⊗ F)`. The first component describes
polynomials without a letter `m_j`, and the second one polynomials with one such letter in the mode `-1`. To the
operator `Ê_x₍ₘ₎` there belong the operators `flowOp` and `flowTensorOp`, the multiplications by its free letter. The
operator that belongs to `m_j₍₋₁₎` maps `(f, z)` to `(0, m_j ⊗ f)`, and to `m_j₍ₘ₎` with `m ≠ -1` there belongs zero. -/
def flowLetter : Neg I q ⊕ J → ℤ → Module.End K (LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p)
  | .inl x, m => (flowOp K p g x.1 m).prodMap (flowTensorOp g (innerRep ρ) x.1 m)
  | .inr j, m => letterSubst q ρ (.inr j) m

omit [Fintype I] in
/-- The operator that belongs to a mode of a hatted current. -/
theorem flowLetter_inl (x : Neg I q) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    flowLetter q g ρ (.inl x) m z = (flowOp K p g x.1 m z.1, flowTensorOp g (innerRep ρ) x.1 m z.2) := rfl

omit [Fintype I] in
/-- The operator that belongs to a mode of a letter `m_j`. -/
theorem flowLetter_inr (j : J) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    flowLetter q g ρ (.inr j) m z = if m = -1 then (0, Finsupp.single j 1 ⊗ₜ z.1) else 0 :=
  letterSubst_inr q ρ j m z

omit [Fintype I] in
variable {q} in
/-- The operator `flowTensorOp` on the vectors `m_j ⊗ f`. -/
theorem flowTensorOp_single (x : Row n I × Row n I) (m : ℤ) (j : J) (f : LineFree K n p) :
    flowTensorOp g (innerRep ρ) x m (Finsupp.single j 1 ⊗ₜ f) =
      Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (ρ.par j) •
        (Finsupp.single j (1 : K) ⊗ₜ[K] flowOp K p g x m f) := by
  rw [flowTensorOp_apply, flowOp_apply]
  rcases h : flowFree g x m with _ | w
  · rw [Option.elim_none, Option.elim_none, TensorProduct.tmul_zero, smul_zero]
  · rw [Option.elim_some, Option.elim_some, letterOp_tmul, (innerRep ρ).signOp_single, (flowFree_spec (p := p) h).2,
      mul_one, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- **The operators of the substitution supercommute.** -/
private theorem flowLetter_comm (a b : Neg I q ⊕ J) (l m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    flowLetter q g ρ a l (flowLetter q g ρ b m z) =
      Parity.koszulSign K (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par a)
        (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par b) • flowLetter q g ρ b m (flowLetter q g ρ a l z) := by
  -- a hatted current and a letter
  have h : ∀ (x : Neg I q) (j : J) (l m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p),
      flowLetter q g ρ (.inl x) l (flowLetter q g ρ (.inr j) m z) =
        Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (ρ.par j) •
          flowLetter q g ρ (.inr j) m (flowLetter q g ρ (.inl x) l z) := fun x j l m z => by
    rw [flowLetter_inr, flowLetter_inr]
    split_ifs with hm
    · rw [flowLetter_inl, flowLetter_inl, map_zero, flowTensorOp_single, Prod.smul_mk, smul_zero]
    · rw [map_zero, smul_zero]
  rcases a with x | i <;> rcases b with y | j
  · rw [flowLetter_inl, flowLetter_inl, flowLetter_inl, flowLetter_inl, flowOp_flowOp, flowTensorOp_comm, Prod.smul_mk]
    rfl
  · exact h x j l m z
  · rw [h y i m l z, smul_smul]
    refine Eq.trans ?_ (congrArg (· • _) ?_ : (1 : K) • _ = _)
    · exact (one_smul K _).symm
    · change 1 = Parity.koszulSign K (ρ.par i) (rowParity p y.1.1 + rowParity p y.1.2) *
        Parity.koszulSign K (rowParity p y.1.1 + rowParity p y.1.2) (ρ.par i)
      rw [Parity.koszulSign_comm K (ρ.par i)]
      exact (Parity.koszulSign_mul_self K _ _).symm
  · exact letterSubst_comm q Ψ ρ (.inr i) (.inr j) l m z

/-- The substitution defines a linear map on the polynomials. -/
theorem exists_flowPoly : ∃ Φ : LettersPoly q Ψ ρ →ₗ[K] LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p,
    Φ (Voa.vac _) = (Voa.vac _, 0) ∧ ∀ a m s, m < 0 → Φ (Voa.op _ a m s) = flowLetter q g ρ a m (Φ s) :=
  exists_freeLift _ (fun a b l m _ _ z => flowLetter_comm q g Ψ ρ a b l m z) _

/-- **The substitution as a linear map** on the polynomials in the creation operators `Ê_x₍ₘ₎`, `x ∈ 𝔭`, and `m_j₍ₘ₎`,
`m < 0`. The operators `Ê_x₍ₘ₎` with a free letter are replaced by it, and the other ones by zero. The value on a
polynomial is the pair of the results for its terms without letters `m_j` and for its terms with exactly one such letter
`m_j₍₋₁₎` (`flowLetter`). -/
def flowPoly : LettersPoly q Ψ ρ →ₗ[K] LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p :=
  (exists_flowPoly q g Ψ ρ).choose

/-- The value on the polynomial `1`. -/
theorem flowPoly_vac : flowPoly q g Ψ ρ (Voa.vac _) = (Voa.vac _, 0) := (exists_flowPoly q g Ψ ρ).choose_spec.1

/-- The value on the product with a letter. -/
theorem flowPoly_op (a : Neg I q ⊕ J) {m : ℤ} (hm : m < 0) (s : LettersPoly q Ψ ρ) :
    flowPoly q g Ψ ρ (Voa.op _ a m s) = flowLetter q g ρ a m (flowPoly q g Ψ ρ s) :=
  (exists_flowPoly q g Ψ ρ).choose_spec.2 a m s hm

end Definition

section Symmetry

variable {q : Fin n} {g : Fin n → ℕ} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

/-- **The substitution commutes with the action of `𝔤𝔩(M|L)`.** Here `T` is the derivation of the polynomials that is
given by the bracket with `Ê_ab`. -/
theorem flowPoly_zeroMode {X : Neg I q} {x : I × I} (hX : X.1 = (.inr x.1, .inr x.2))
    {T : Module.End K (LettersPoly q Ψ ρ)} (hT0 : T (Voa.vac _) = 0)
    (hT : ∀ y m s, m < 0 → T (Voa.op _ y m s) =
      Parity.koszulSign K (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par y) • Voa.op _ y m (T s) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m s) (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y))
    (s : LettersPoly q Ψ ρ) : flowPoly q g Ψ ρ (T s) =
      (lineDer K n p x (flowPoly q g Ψ ρ s).1, lineOp n (innerRep ρ) x (flowPoly q g Ψ ρ s).2) := by
  refine Voa.linearMap_ext (M := LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) (f := flowPoly q g Ψ ρ ∘ₗ T)
    (g := LinearMap.comp ((lineDer K n p x).prodMap (lineOp n (innerRep ρ) x)) (flowPoly q g Ψ ρ)) ?_
    (fun y m s hm hs => ?_) s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT0, map_zero, flowPoly_vac]
    exact Prod.ext (lineDer_vac K n p x).symm (map_zero (lineOp n (innerRep ρ) x)).symm
  · have hs' : flowPoly q g Ψ ρ (T s) =
        (lineDer K n p x (flowPoly q g Ψ ρ s).1, lineOp n (innerRep ρ) x (flowPoly q g Ψ ρ s).2) := hs
    have hp : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X) = p x.1 + p x.2 := by
      change rowParity p X.1.1 + rowParity p X.1.2 = _
      rw [hX]; rfl
    have h2 : flowPoly q g Ψ ρ (Finsupp.linearCombination K (fun c => Voa.op _ c m s)
        (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y)) =
          Finsupp.linearCombination K (fun c => flowLetter q g ρ c m (flowPoly q g Ψ ρ s))
            (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y) := by
      rw [Finsupp.apply_linearCombination]
      exact congrArg (fun F => Finsupp.linearCombination K F _) (funext fun c => flowPoly_op q g Ψ ρ c hm s)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hT y m s hm, map_add, map_smul, flowPoly_op _ _ _ _ _ hm, hs', h2,
      flowPoly_op _ _ _ _ _ hm, hp]
    rcases y with y | j
    · -- a hatted current
      have h1 : Finsupp.linearCombination K (fun c => flowLetter q g ρ c m (flowPoly q g Ψ ρ s))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) (.inl y)) =
            Finsupp.linearCombination K (fun z : Neg I q => (flowOp K p g z.1 m (flowPoly q g Ψ ρ s).1,
              flowTensorOp g (innerRep ρ) z.1 m (flowPoly q g Ψ ρ s).2)) ((negOPE p q Ψ).lin X y) :=
        Finsupp.linearCombination_mapDomain K _ _
      refine (congrArg₂ (· + ·) rfl (h1.trans (linComb_prod (M := LineFree K n p) (N := (J →₀ K) ⊗[K] LineFree K n p)
        _ _ _))).trans ?_
      exact Prod.ext (lineDer_flowOp Ψ hX y m _).symm (lineOp_flowTensorOp Ψ (innerRep ρ) hX y m _).symm
    · -- a letter
      have h1 : Finsupp.linearCombination K (fun c => flowLetter q g ρ c m (flowPoly q g Ψ ρ s))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) (.inr j)) =
            Finsupp.linearCombination K (fun i => letterSubst q ρ (.inr i) m (flowPoly q g Ψ ρ s)) (ρ.act X.1 j) :=
        Finsupp.linearCombination_mapDomain K _ _
      rw [h1, linComb_letterSubst, flowLetter_inr, flowLetter_inr]
      split_ifs
      · refine Prod.ext ?_ ?_
        · change _ • (0 : LineFree K n p) + 0 = lineDer K n p x 0
          rw [smul_zero, add_zero, map_zero]
        · change Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) • (Finsupp.single j 1 ⊗ₜ[K] lineDer K n p x _) +
            ρ.act X.1 j ⊗ₜ[K] _ = lineOp n (innerRep ρ) x (Finsupp.single j 1 ⊗ₜ _)
          rw [lineOp_tmul, (innerRep ρ).op_single, one_smul, (innerRep ρ).signOp_single, mul_one, hX,
            TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one, add_comm]
          rfl
      · rw [smul_zero, add_zero]
        exact (map_zero _).symm

variable (hg : IsFlowShape q g)
include hg

/-- **The substitution preserves the weights**: it maps the operator of the line weight on the polynomials to the
operators of the weight on `F` and on `ρ ⊗ F`, where the basis vector `m_j` has the weight `∑_i γ_i wt_j(i)`. -/
theorem flowPoly_energy (s : LettersPoly q Ψ ρ) :
    flowPoly q g Ψ ρ (degOp (commOPE_isDegree (flowLineDeg q g ρ)) s) =
      (degOp (commOPE_isDegree (flowFreeDeg I g q)) (flowPoly q g Ψ ρ s).1,
        flowFreeEnergy p g q (flowBlockWeight g ρ) (flowPoly q g Ψ ρ s).2) := by
  set E : Module.End K (LineFree K n p) := degOp (commOPE_isDegree (flowFreeDeg I g q))
  refine Voa.linearMap_ext (M := LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p)
    (f := flowPoly q g Ψ ρ ∘ₗ degOp (commOPE_isDegree (flowLineDeg q g ρ)))
    (g := LinearMap.comp (E.prodMap (flowFreeEnergy p g q (flowBlockWeight g ρ))) (flowPoly q g Ψ ρ)) ?_
    (fun y m s hm hs => ?_) s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_vac, map_zero, flowPoly_vac]
    exact Prod.ext (degOp_vac (commOPE_isDegree _)).symm
      (map_zero (flowFreeEnergy p g q (flowBlockWeight g ρ))).symm
  · have hs' : flowPoly q g Ψ ρ (degOp (commOPE_isDegree (flowLineDeg q g ρ)) s) =
        (E (flowPoly q g Ψ ρ s).1, flowFreeEnergy p g q (flowBlockWeight g ρ) (flowPoly q g Ψ ρ s).2) := hs
    rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_op, map_add, map_smul, flowPoly_op _ _ _ _ _ hm,
      flowPoly_op _ _ _ _ _ hm, hs']
    rcases y with y | j
    · exact Prod.ext (flowDeg_flowOp hg y.1 m _).symm (flowFreeEnergy_flowTensorOp hg _ _ y.1 m _).symm
    · rw [flowLetter_inr, flowLetter_inr]
      split_ifs with h
      · refine Prod.ext ?_ ?_
        · change _ • (0 : LineFree K n p) + 0 = E 0
          rw [smul_zero, add_zero, map_zero]
        · change ((flowBlockWeight g ρ j - (m + 1) : ℤ) : K) • (Finsupp.single j 1 ⊗ₜ[K] _) +
            Finsupp.single j 1 ⊗ₜ[K] _ = wtOp K (flowBlockWeight g ρ) (Finsupp.single j 1) ⊗ₜ _ +
              Finsupp.single j 1 ⊗ₜ E _
          rw [wtOp, Finsupp.linearCombination_single, one_smul, h, TensorProduct.smul_tmul', Finsupp.smul_single,
            smul_eq_mul, mul_one, neg_add_cancel, sub_zero]
          rfl
      · rw [smul_zero, add_zero]
        exact (map_zero _).symm

end Symmetry

end Substitution

/-! ### The words and their rank filtration -/

section Words

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

variable (K p) in
/-- The polynomial in the free letters that belongs to a word in the creation operators of the hatted currents. It is
zero if one of these operators does not have a free letter. -/
def flowWord {q : Fin n} (g : Fin n → ℕ) (l : List (Neg I q × ℤ)) : LineFree K n p :=
  l.foldr (fun x f => flowOp K p g x.1.1 x.2 f) (Voa.vac _)

variable [Finite J] (q : Fin n) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The elements of `ρ ⊗ F` of rank smaller than `k`**: the span of the vectors `m_j ⊗ w`, where `w` belongs to a word
in the creation operators of the hatted currents, such that the rank of this word plus the rank of `m_j` is smaller than
`k`. -/
def flowRankLT (k : ℕ) : Submodule K ((J →₀ K) ⊗[K] LineFree K n p) :=
  Submodule.span K {z | ∃ (j : J) (l : List (Neg I q × ℤ)), (∀ x ∈ l, x.2 < 0) ∧
    wordRank (fun x => flowRank I q (.inl x)) l + flowLetterRank q ρ j < k ∧
      z = Finsupp.single j 1 ⊗ₜ flowWord K p g l}

end Words

end W1Infinity.BRST.Hook
