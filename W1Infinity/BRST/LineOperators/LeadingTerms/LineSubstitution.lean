module

public import W1Infinity.BRST.LineOperators.LeadingTerms.SubstitutionOperators

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The substitution of the hatted currents by free fields, with letters

Let `n ≥ 1`, and let `ρ` be a representation of `𝔤𝔩(M+n|L)` with the weight basis `m_j`. The leading parts of the
vectors of the affine algebra of `𝔭` with the letters `m_j` are polynomials in the letters `Ê_x₍₋ᵢ₎`, `x ∈ 𝔭`, and
`m_j₍₋ᵢ₎` (`LettersPoly q Ψ ρ`). Let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`,
`y_a₍₋ᵢ₎` (`LineFree K n p`). This file contains the substitution

      Ê_{k,0}₍₋ᵢ₎ ↦ t_k₍₋ᵢ₎,      Ê_{a,0}₍₋ᵢ₎ ↦ y_a₍₋ᵢ₎,      Ê_{n-1,a}₍₋ᵢ₎ ↦ x_a₍₋ᵢ₎,

which maps the other letters `Ê_x` to zero.

* `tensorSubst ρ x m`: the operator on `ρ ⊗ F` that belongs to the letter `Ê_x₍ₘ₎`. It is the operator
  `lineSubst K p x m` of `SubstitutionOperators` on `F`, with the sign for the exchange of `Ê_x` with the vectors of
  `ρ`.
* `polySubst q Ψ ρ`: **the substitution, as a linear map** from the polynomials to `F × (ρ ⊗ F)`. The first component
  belongs to the terms without letters `m_j`, and the second one to the terms with exactly one such letter, in the mode
  `-1`. The terms with a letter `m_j₍₋ᵢ₎`, `i ≥ 2`, and the terms with more than one letter `m_j` are mapped to zero.
* `innerRep ρ`: the restriction of `ρ` to `𝔤𝔩(M|L)`.
* `polySubst_zeroMode`: **the substitution commutes with the action of `𝔤𝔩(M|L)`**, which is given on the polynomials by
  the bracket with the currents of `𝔤𝔩(M|L)`. This follows from the corresponding property of the operators `lineSubst`
  (`lineDer_lineSubst`).
* `polySubst_energy`: **the substitution preserves the line weights** of `HookLineEnergy` and the weights of `LineFree`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The substitution of the letters -/

section Substitution

variable [Fintype I] (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The restriction to `𝔤𝔩(M|L)`** of a representation of `𝔤𝔩(M+n|L)`. -/
def innerRep : GlRep K p J := ρ.restrict (e := Sum.inr) Sum.inr_injective

omit [Algebra ℚ K] [Fintype I] in
/-- The operators of the matrix units of `𝔤𝔩(M|L)` in the restriction are those of `ρ`. -/
theorem innerRep_op (x : I × I) : (innerRep ρ).op x = ρ.op (.inr x.1, .inr x.2) := rfl

omit [Algebra ℚ K] [Fintype I] in
/-- The sign operators of the restriction are those of `ρ`. -/
theorem innerRep_signOp (r : Parity) : (innerRep ρ).signOp r = ρ.signOp r := rfl

/-- **The operator on the tensor product `ρ ⊗ F`** that belongs to the letter `Ê_x₍ₘ₎`: a sign operator on `ρ`, and the
operator `lineSubst` on `F`. -/
def tensorSubst (x : Row n I × Row n I) (m : ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (ρ.signOp (rowParity p x.1 + rowParity p x.2)) (lineSubst K p x m)

omit [Fintype I] in
/-- The operator on a pure tensor. -/
theorem tensorSubst_tmul (x : Row n I × Row n I) (m : ℤ) (u : J →₀ K) (f : LineFree K n p) :
    tensorSubst ρ x m (u ⊗ₜ f) = ρ.signOp (rowParity p x.1 + rowParity p x.2) u ⊗ₜ lineSubst K p x m f := rfl

/-- **The substitution of the letters**, as operators on `F × (ρ ⊗ F)`. The first component describes polynomials
without a letter `m_j`, and the second one polynomials with one such letter in the mode `-1`. To the letter `Ê_x₍ₘ₎`
there belong the operators `lineSubst` and `tensorSubst` on the two components. The operator that belongs to `m_j₍₋₁₎`
maps `(f, z)` to `(0, m_j ⊗ f)`, and to `m_j₍ₘ₎` with `m ≠ -1` there belongs the operator zero. -/
def letterSubst : Neg I q ⊕ J → ℤ → Module.End K (LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p)
  | .inl x, m => (lineSubst K p x.1 m).prodMap (tensorSubst ρ x.1 m)
  | .inr j, m => if m = -1 then
      LinearMap.prod 0 (TensorProduct.mk K (J →₀ K) (LineFree K n p) (Finsupp.single j 1) ∘ₗ LinearMap.fst K _ _) else 0

omit [Fintype I] in
/-- The substitution of a hatted current. -/
theorem letterSubst_inl (x : Neg I q) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    letterSubst q ρ (.inl x) m z = (lineSubst K p x.1 m z.1, tensorSubst ρ x.1 m z.2) := rfl

omit [Fintype I] in
/-- The substitution of a letter `m_j`. -/
theorem letterSubst_inr (j : J) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    letterSubst q ρ (.inr j) m z = if m = -1 then (0, Finsupp.single j 1 ⊗ₜ z.1) else 0 := by
  by_cases h : m = -1
  · rw [ite_eq_left h]
    change (if m = -1 then _ else (0 : Module.End K _)) z = _
    rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    change (if m = -1 then _ else (0 : Module.End K _)) z = _
    rw [ite_eq_right h]; rfl

omit [Fintype I] in
/-- The operators `tensorSubst` supercommute. -/
theorem tensorSubst_comm (x y : Row n I × Row n I) (l m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    tensorSubst ρ x l (tensorSubst ρ y m z) =
      Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p y.1 + rowParity p y.2) •
        tensorSubst ρ y m (tensorSubst ρ x l z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h', smul_add]
  | tmul u f =>
    rw [tensorSubst_tmul, tensorSubst_tmul, tensorSubst_tmul, tensorSubst_tmul, lineSubst_comm, ρ.signOp_signOp,
      ρ.signOp_signOp, TensorProduct.tmul_smul, Parity.add_comm (rowParity p x.1 + rowParity p x.2)]

/-- **The operators of the substitution supercommute.** -/
theorem letterSubst_comm (a b : Neg I q ⊕ J) (l m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    letterSubst q ρ a l (letterSubst q ρ b m z) =
      Parity.koszulSign K (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par a)
        (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par b) • letterSubst q ρ b m (letterSubst q ρ a l z) := by
  -- a hatted current and a letter
  have h : ∀ (x : Neg I q) (j : J) (l m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p),
      letterSubst q ρ (.inl x) l (letterSubst q ρ (.inr j) m z) =
        Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (ρ.par j) •
          letterSubst q ρ (.inr j) m (letterSubst q ρ (.inl x) l z) := fun x j l m z => by
    rw [letterSubst_inr, letterSubst_inr]
    split_ifs with hm
    · rw [letterSubst_inl, letterSubst_inl, map_zero, tensorSubst_tmul, ρ.signOp_single, mul_one, Prod.smul_mk,
        smul_zero, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [map_zero, smul_zero]
  rcases a with x | i <;> rcases b with y | j
  · rw [letterSubst_inl, letterSubst_inl, letterSubst_inl, letterSubst_inl, lineSubst_comm, tensorSubst_comm,
      Prod.smul_mk]
    rfl
  · exact h x j l m z
  · rw [h y i m l z, smul_smul]
    refine Eq.trans ?_ (congrArg (· • _) ?_ : (1 : K) • _ = _)
    · exact (one_smul K _).symm
    · change 1 = Parity.koszulSign K (ρ.par i) (rowParity p y.1.1 + rowParity p y.1.2) *
        Parity.koszulSign K (rowParity p y.1.1 + rowParity p y.1.2) (ρ.par i)
      rw [Parity.koszulSign_comm K (ρ.par i)]
      exact (Parity.koszulSign_mul_self K _ _).symm
  · rw [letterSubst_inr, letterSubst_inr, letterSubst_inr, letterSubst_inr]
    split_ifs <;> refine Prod.ext ?_ ?_ <;> simp

/-- **The polynomials in the letters** `Ê_x₍₋ₘ₎`, `x ∈ 𝔭`, and `m_j₍₋ₘ₎`. -/
abbrev LettersPoly : Type _ := (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par).Voa

/-- The substitution defines a linear map on the polynomials. -/
theorem exists_polySubst : ∃ Φ : LettersPoly q Ψ ρ →ₗ[K] LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p,
    Φ (Voa.vac _) = (Voa.vac _, 0) ∧ ∀ a m s, m < 0 → Φ (Voa.op _ a m s) = letterSubst q ρ a m (Φ s) :=
  exists_freeLift _ (fun a b l m _ _ z => letterSubst_comm q Ψ ρ a b l m z) _

/-- **The substitution of the letters as a linear map** on the polynomials in the letters `Ê_x₍₋ₘ₎`, `m_j₍₋ₘ₎`. -/
def polySubst : LettersPoly q Ψ ρ →ₗ[K] LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p :=
  (exists_polySubst q Ψ ρ).choose

/-- The value on the polynomial `1`. -/
theorem polySubst_vac : polySubst q Ψ ρ (Voa.vac _) = (Voa.vac _, 0) := (exists_polySubst q Ψ ρ).choose_spec.1

/-- The value on the product with a letter. -/
theorem polySubst_op (a : Neg I q ⊕ J) {m : ℤ} (hm : m < 0) (s : LettersPoly q Ψ ρ) :
    polySubst q Ψ ρ (Voa.op _ a m s) = letterSubst q ρ a m (polySubst q Ψ ρ s) :=
  (exists_polySubst q Ψ ρ).choose_spec.2 a m s hm

end Substitution

/-! ### The action of `𝔤𝔩(M|L)` and the weights -/

section Symmetry

variable [Fintype I] {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

omit [Fintype I] in
/-- **The action of `𝔤𝔩(M|L)` on the operators `tensorSubst`** is given by the bracket with `E_ab`. -/
theorem lineOp_tensorSubst (x : I × I) (y : Row n I × Row n I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n (innerRep ρ) x (tensorSubst ρ y m z) =
      Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) •
          tensorSubst ρ y m (lineOp n (innerRep ρ) x z) +
        ((if (.inr x.2 : Row n I) = y.1 then tensorSubst ρ (.inr x.1, y.2) m z else 0) -
          Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) •
            if y.2 = .inr x.1 then tensorSubst ρ (y.1, .inr x.2) m z else 0) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' =>
    simp only [map_add, h, h', smul_add]
    split_ifs <;> simp only [smul_zero, smul_add] <;> abel
  | tmul u f =>
    -- the parity of the bracket is the sum of the two parities
    have h1 : (if (.inr x.2 : Row n I) = y.1 then tensorSubst ρ (.inr x.1, y.2) m (u ⊗ₜ f) else 0) =
        ρ.signOp (p x.1 + p x.2 + (rowParity p y.1 + rowParity p y.2)) u ⊗ₜ[K]
          (if (.inr x.2 : Row n I) = y.1 then lineSubst K p (.inr x.1, y.2) m f else 0) := by
      split_ifs with h
      · rw [tensorSubst_tmul, ← h]
        congr 3
        change p x.1 + rowParity p y.2 = p x.1 + p x.2 + (p x.2 + rowParity p y.2)
        cases p x.1 <;> cases p x.2 <;> cases rowParity p y.2 <;> rfl
      · rw [TensorProduct.tmul_zero]
    have h2 : (if y.2 = .inr x.1 then tensorSubst ρ (y.1, .inr x.2) m (u ⊗ₜ f) else 0) =
        ρ.signOp (p x.1 + p x.2 + (rowParity p y.1 + rowParity p y.2)) u ⊗ₜ[K]
          (if y.2 = .inr x.1 then lineSubst K p (y.1, .inr x.2) m f else 0) := by
      split_ifs with h
      · rw [tensorSubst_tmul, h]
        congr 3
        change rowParity p y.1 + p x.2 = p x.1 + p x.2 + (rowParity p y.1 + p x.1)
        cases p x.1 <;> cases p x.2 <;> cases rowParity p y.1 <;> rfl
      · rw [TensorProduct.tmul_zero]
    have h3 : (innerRep ρ).op x (ρ.signOp (rowParity p y.1 + rowParity p y.2) u) =
        Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) •
          ρ.signOp (rowParity p y.1 + rowParity p y.2) ((innerRep ρ).op x u) := by
      rw [Parity.koszulSign_comm K (p x.1 + p x.2)]
      exact (innerRep ρ).op_signOp x _ u
    rw [h1, h2, tensorSubst_tmul, lineOp_tmul, lineOp_tmul, map_add, tensorSubst_tmul, tensorSubst_tmul, h3,
      lineDer_lineSubst, innerRep_signOp, ρ.signOp_signOp, ρ.signOp_signOp, Parity.add_comm (rowParity p y.1 + _),
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_add]
    abel

omit [Fintype I] in
/-- The operators that belong to a combination `l` of the letters `m_j`: the mode `-1` maps `(f, z)` to `(0, l ⊗ f)`,
and the other modes are zero. -/
theorem linComb_letterSubst (l : J →₀ K) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    Finsupp.linearCombination K (fun i => letterSubst q ρ (.inr i) m z) l =
      if m = -1 then (0, l ⊗ₜ z.1) else 0 := by
  induction l using Finsupp.induction_linear with
  | zero => rw [map_zero, TensorProduct.zero_tmul]; split_ifs <;> rfl
  | add l l' h h' =>
    rw [map_add, h, h', TensorProduct.add_tmul]
    split_ifs
    · rw [Prod.mk_add_mk, add_zero]
    · rw [add_zero]
  | single i c =>
    rw [Finsupp.linearCombination_single, letterSubst_inr]
    split_ifs
    · rw [Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero]

/-- **The substitution commutes with the action of `𝔤𝔩(M|L)`.** Here `T` is the derivation of the polynomials that is
given by the bracket with `Ê_ab`. -/
theorem polySubst_zeroMode {X : Neg I q} {x : I × I} (hX : X.1 = (.inr x.1, .inr x.2))
    {T : Module.End K (LettersPoly q Ψ ρ)} (hT0 : T (Voa.vac _) = 0)
    (hT : ∀ y m s, m < 0 → T (Voa.op _ y m s) =
      Parity.koszulSign K (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par y) • Voa.op _ y m (T s) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m s) (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y))
    (s : LettersPoly q Ψ ρ) : polySubst q Ψ ρ (T s) =
      (lineDer K n p x (polySubst q Ψ ρ s).1, lineOp n (innerRep ρ) x (polySubst q Ψ ρ s).2) := by
  refine Voa.linearMap_ext (M := LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) (f := polySubst q Ψ ρ ∘ₗ T)
    (g := LinearMap.comp ((lineDer K n p x).prodMap (lineOp n (innerRep ρ) x)) (polySubst q Ψ ρ)) ?_
    (fun y m s hm hs => ?_) s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT0, map_zero, polySubst_vac]
    exact Prod.ext (lineDer_vac K n p x).symm (map_zero (lineOp n (innerRep ρ) x)).symm
  · have hs' : polySubst q Ψ ρ (T s) =
        (lineDer K n p x (polySubst q Ψ ρ s).1, lineOp n (innerRep ρ) x (polySubst q Ψ ρ s).2) := hs
    have hp : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X) = p x.1 + p x.2 := by
      change rowParity p X.1.1 + rowParity p X.1.2 = _
      rw [hX]; rfl
    have h2 : polySubst q Ψ ρ (Finsupp.linearCombination K (fun c => Voa.op _ c m s)
        (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y)) =
          Finsupp.linearCombination K (fun c => letterSubst q ρ c m (polySubst q Ψ ρ s))
            (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) y) := by
      rw [Finsupp.apply_linearCombination]
      exact congrArg (fun F => Finsupp.linearCombination K F _) (funext fun c => polySubst_op q Ψ ρ c hm s)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hT y m s hm, map_add, map_smul, polySubst_op _ _ _ _ hm, hs', h2,
      polySubst_op _ _ _ _ hm, hp]
    rcases y with y | j
    · -- a hatted current
      have h1 : Finsupp.linearCombination K (fun c => letterSubst q ρ c m (polySubst q Ψ ρ s))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) (.inl y)) =
            Finsupp.linearCombination K (fun z : Neg I q => (lineSubst K p z.1 m (polySubst q Ψ ρ s).1,
              tensorSubst ρ z.1 m (polySubst q Ψ ρ s).2)) ((negOPE p q Ψ).lin X y) :=
        Finsupp.linearCombination_mapDomain K _ _
      rw [h1, linComb_negOPE p q Ψ X y fun z => (lineSubst K p z m (polySubst q Ψ ρ s).1,
        tensorSubst ρ z m (polySubst q Ψ ρ s).2), hX]
      change _ = (lineDer K n p x (lineSubst K p y.1 m _), lineOp n (innerRep ρ) x (tensorSubst ρ y.1 m _))
      rw [lineDer_lineSubst, lineOp_tensorSubst, letterSubst_inl]
      refine Prod.ext ?_ ?_
      · change _ + (_ - _ • _ : _ × _).1 = _
        split_ifs <;> rfl
      · split_ifs <;> rfl
    · -- a letter
      have h1 : Finsupp.linearCombination K (fun c => letterSubst q ρ c m (polySubst q Ψ ρ s))
          (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X) (.inr j)) =
            Finsupp.linearCombination K (fun i => letterSubst q ρ (.inr i) m (polySubst q Ψ ρ s)) (ρ.act X.1 j) :=
        Finsupp.linearCombination_mapDomain K _ _
      rw [h1, linComb_letterSubst, letterSubst_inr, letterSubst_inr]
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

/-! ### The weights -/

omit [Fintype I] in
/-- **The operators `tensorSubst` have definite weights**: the operator that belongs to `Ê_rs₍ₘ₎` raises the weight by
`col r - col s - m`, where the rows of `I` belong to the last column. -/
theorem lineEnergy_tensorSubst (k : J → ℤ) (x : Row n I × Row n I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineEnergy n p k (tensorSubst ρ x m z) = ((lineCol x.1 - lineCol x.2 - m : ℤ) : K) • tensorSubst ρ x m z +
      tensorSubst ρ x m (lineEnergy n p k z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h', smul_add]; abel
  | tmul u f =>
    have h1 : wtOp K k (ρ.signOp (rowParity p x.1 + rowParity p x.2) u) =
        ρ.signOp (rowParity p x.1 + rowParity p x.2) (wtOp K k u) := by
      ext j
      rw [wtOp_apply, ρ.signOp_apply, ρ.signOp_apply, wtOp_apply]
      ring
    rw [tensorSubst_tmul, lineEnergy_tmul, lineEnergy_tmul, map_add, tensorSubst_tmul, tensorSubst_tmul, h1,
      energy_lineSubst, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel

variable (q Ψ ρ) in
omit [Algebra ℚ K] in
/-- The line weights of the modes (`hookLineDeg`) define an operator on the polynomials, because all letters
supercommute. -/
theorem polyDeg_isDegree : ModeAlg.IsDegree K (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) fun a m =>
    ((hookLineDeg q ρ a m : ℤ) : K) := commOPE_isDegree _

/-- **The substitution preserves the weights**: it maps the operator of the line weight on the polynomials to the
operators of the weight on `F` and on `ρ ⊗ F`, where the basis vector `m_j` has the weight `blockWeight ρ j`. -/
theorem polySubst_energy (s : LettersPoly q Ψ ρ) : polySubst q Ψ ρ (degOp (polyDeg_isDegree q Ψ ρ) s) =
    ((lineWeight K n p).energy (polySubst q Ψ ρ s).1, lineEnergy n p (blockWeight ρ) (polySubst q Ψ ρ s).2) := by
  refine Voa.linearMap_ext (M := LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p)
    (f := polySubst q Ψ ρ ∘ₗ degOp (polyDeg_isDegree q Ψ ρ))
    (g := LinearMap.comp ((lineWeight K n p).energy.prodMap (lineEnergy n p (blockWeight ρ))) (polySubst q Ψ ρ)) ?_
    (fun y m s hm hs => ?_) s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_vac, map_zero, polySubst_vac]
    exact Prod.ext (Weight.energy_vac _).symm (map_zero (lineEnergy n p (blockWeight ρ))).symm
  · have hs' : polySubst q Ψ ρ (degOp (polyDeg_isDegree q Ψ ρ) s) = ((lineWeight K n p).energy (polySubst q Ψ ρ s).1,
        lineEnergy n p (blockWeight ρ) (polySubst q Ψ ρ s).2) := hs
    rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_op, map_add, map_smul, polySubst_op _ _ _ _ hm,
      polySubst_op _ _ _ _ hm, hs']
    rcases y with y | j
    · refine Prod.ext ?_ ?_
      · exact (energy_lineSubst y.1 m _).symm
      · exact (lineEnergy_tensorSubst (blockWeight ρ) y.1 m _).symm
    · rw [letterSubst_inr, letterSubst_inr]
      split_ifs with h
      · refine Prod.ext ?_ ?_
        · change _ • (0 : LineFree K n p) + 0 = (lineWeight K n p).energy 0
          rw [smul_zero, add_zero, map_zero]
        · change ((blockWeight ρ j - (m + 1) : ℤ) : K) • (Finsupp.single j 1 ⊗ₜ[K] _) + Finsupp.single j 1 ⊗ₜ[K] _ =
            lineEnergy n p (blockWeight ρ) (Finsupp.single j 1 ⊗ₜ _)
          rw [lineEnergy_tmul, wtOp, Finsupp.linearCombination_single, one_smul, h, TensorProduct.smul_tmul',
            Finsupp.smul_single, smul_eq_mul, mul_one, neg_add_cancel, sub_zero]
      · rw [smul_zero, add_zero]
        exact (map_zero _).symm

end Symmetry

end W1Infinity.BRST.Hook
