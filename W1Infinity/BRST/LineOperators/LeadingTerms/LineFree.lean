module

public import W1Infinity.BRST.CreationOperators
public import W1Infinity.BRST.Grading
public import W1Infinity.BRST.Representations.GlMorphisms
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The free fields for the upper bound of the line spaces

The upper bound for the line spaces compares homomorphisms with equivariant maps to a free supercommutative algebra. Let
`I` be the set of the indices of `𝔤𝔩(M|L)` with the parities `p`, and let `n ≥ 0`.

* `LineFree K n p`: **the free supercommutative algebra `F`** with the generators `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, where
  `0 ≤ k < n`, `a ∈ I` and `i ≥ 1`. The letters `t_k` are even, and `x_a`, `y_a` have the parity of `a`. This is the
  algebra of the polynomials of `SymbolsAlgebra` for these letters.
* `lineDer x`: the action of the matrix unit `x` of `𝔤𝔩(M|L)` on `F` by a derivation. The `y_a` transform like the basis
  of the defining representation, the `x_a` like the dual basis, and the `t_k` are invariant (`lineAct`).
* `lineWeight`: the weights `k + i` of `t_k₍₋ᵢ₎`, `i` of `x_a₍₋ᵢ₎`, and `n - 1 + i` of `y_a₍₋ᵢ₎`. The corresponding
  weight for the line spaces is called the *line weight* (`MatterLeading`, `HookLineEnergy`). With these weights the
  numbers of the equivariant maps are bounded by the numbers of chains of horizontal strips, for representations of
  contravariant type (`ChainCount`).
* `lineOp n τ x`, `lineEnergy n p k`: the action of the matrix units `x` of `𝔤𝔩(M|L)` on `τ ⊗ F` for a representation
  `τ` with the basis `J`, and the operator of the weight, where the basis vector `j` of `τ` has the weight `k j`. The
  matrix units act with the usual sign, `E(u ⊗ f) = Eu ⊗ f + (-1)^{|E||u|} u ⊗ Ef`.
* `lineInv n τ k σ w`: **the equivariant maps of the weight `w` from a representation `σ` to `τ ⊗ F`**. An element is a
  family `Φ` of vectors of `τ ⊗ F`, indexed by the basis of `σ`, with `E_x Φ_j = ∑_i σ(x)_{ij} Φ_i`, such that all `Φ_j`
  have the weight `w`.
* `finite_lineInv`: **these spaces have finite dimensions**, if the bases of `τ` and `σ` are finite. `lineInv_eq_bot`:
  they are zero for `w < 0`, if all weights `k j` are at least zero.

For the line spaces for `N = M` one takes `n = 0`, `k = 0` and the label `τ = ρ`. For `N = M + n` one takes for `τ` the
restriction to `𝔤𝔩(M|L)` of the label `ρ`, which is a representation of `𝔤𝔩(M+n|L)`, and the weights `k j` of
`HookLineEnergy`.

*Proof of the finiteness.* For `n = 0` the letters `y_a₍₋₁₎` have the weight zero, so the weight spaces of `F` can have
infinite dimensions. But the number of the letters `y` minus the number of the letters `x` is the eigenvalue of the
operator `∑_a E_aa`. In the component of an equivariant map that belongs to given basis vectors of `τ` and `σ` this
number is determined by the weights of these vectors. Twice the weight plus this number is the weight for a system of
weights in which all letters have a positive weight, and for this system the weight spaces have finite dimensions.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### The algebra of the letters `t_k`, `x_a`, `y_a` -/

section Letters

variable (K : Type*) [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] (n : ℕ) (p : I → Parity)

/-- The parities of the letters: `t_k` is even, and `x_a`, `y_a` have the parity of `a`. In the index type
`Fin n ⊕ (I ⊕ I)` the first summand belongs to the letters `t_k`, the second one to `x_a` and the third one to `y_a`. -/
def linePar : Fin n ⊕ (I ⊕ I) → Parity := Sum.elim (fun _ => Parity.even) (Sum.elim p p)

/-- **The free supercommutative algebra** of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` with `0 ≤ k < n`, `a ∈ I` and
`i ≥ 1`. -/
abbrev LineFree : Type _ := SymbolAlgebra K (linePar n p)

/-- The action of the matrix unit `E_x`, `x = (a, b)`, on the letters: `E_ab y_c = δ_bc y_a`,
`E_ab x_c = -(-1)^{(|a|+|b|)|c|} δ_ac x_b` and `E_ab t_k = 0`. -/
def lineAct (x : I × I) : Fin n ⊕ (I ⊕ I) → (Fin n ⊕ (I ⊕ I)) →₀ K
  | .inl _ => 0
  | .inr (.inl c) =>
    if x.1 = c then -Parity.koszulSign K (p x.1 + p x.2) (p c) • Finsupp.single (.inr (.inl x.2)) 1 else 0
  | .inr (.inr c) => if x.2 = c then Finsupp.single (.inr (.inr x.1)) 1 else 0

omit [Algebra ℚ K] in
/-- The matrix unit `E_ab` changes the parity by `|a| + |b|`. -/
theorem lineAct_par (x : I × I) (g : Fin n ⊕ (I ⊕ I)) :
    ∀ c ∈ (lineAct K n p x g).support, linePar n p c = linePar n p g + (p x.1 + p x.2) := by
  classical
  intro c hc
  rcases g with k | a | a
  · exact absurd hc (Finset.notMem_empty _)
  · change c ∈ (if x.1 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
    split_ifs at hc with h
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hc))]
      change p x.2 = p a + (p x.1 + p x.2)
      rw [h, ← Parity.add_assoc, Parity.add_self, Parity.even_add]
    · exact absurd hc (Finset.notMem_empty _)
  · change c ∈ (if x.2 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
    split_ifs at hc with h
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
      change p x.1 = p a + (p x.1 + p x.2)
      rw [h, Parity.add_comm (p x.1), ← Parity.add_assoc, Parity.add_self, Parity.even_add]
    · exact absurd hc (Finset.notMem_empty _)

/-- **The action of `𝔤𝔩(M|L)` on the algebra of the letters** by derivations. -/
def lineDer (x : I × I) : Module.End K (LineFree K n p) := letterDer (linePar n p) (p x.1 + p x.2) (lineAct K n p x)

/-- The matrix units annihilate the polynomial `1`. -/
theorem lineDer_vac (x : I × I) : lineDer K n p x (Voa.vac _) = 0 :=
  (isDerivation_letterDer (lineAct_par K n p x)).vac

/-- **The matrix units act as derivations**: the value on `g₍ₘ₎v` for a letter `g`. -/
theorem lineDer_op (x : I × I) (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (v : LineFree K n p) :
    lineDer K n p x (Voa.op _ g m v) =
      Parity.koszulSign K (p x.1 + p x.2) (linePar n p g) • Voa.op _ g m (lineDer K n p x v) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g) := by
  rw [lineDer, letterDer_op (lineAct_par K n p x), add_comm, ← opl_apply, opl_eq_prod]

/-- **The weights of the letters**: `t_k₍₋ᵢ₎` has the weight `k + i`, `x_a₍₋ᵢ₎` the weight `i`, and `y_a₍₋ᵢ₎` the weight
`n - 1 + i`. -/
def lineWeight : Weight (commOPE K (linePar n p)) where
  scale := 1
  wt := Sum.elim (fun k => k + 1) (Sum.elim (fun _ => 1) fun _ => n)
  lin _ _ _ h := absurd h (Finset.notMem_empty _)
  simple _ _ _ := rfl
  double _ _ _ := rfl

/-- Weights for which all letters have a positive weight. They are twice the weights `lineWeight`, plus the number of
the letters `y`, minus the number of the letters `x`. -/
private def lineWeight' : Weight (commOPE K (linePar n p)) where
  scale := 2
  wt := Sum.elim (fun k => 2 * (k + 1)) (Sum.elim (fun _ => 1) fun _ => 2 * n + 1)
  lin _ _ _ h := absurd h (Finset.notMem_empty _)
  simple _ _ _ := rfl
  double _ _ _ := rfl

variable [Fintype I]

/-- The energy operator for the weights `lineWeight'` is twice the energy operator for `lineWeight`, plus the operator
`∑_a E_aa`, which counts the letters `y` minus the letters `x`. -/
private theorem energy'_eq (v : LineFree K n p) : (lineWeight' K n p).energy v =
    (2 : K) • (lineWeight K n p).energy v + ∑ a, lineDer K n p (a, a) v := by
  set w := lineWeight K n p
  set w' := lineWeight' K n p
  have e : (2 : K) • w.energy v + ∑ a, lineDer K n p (a, a) v = ((2 : K) • w.energy + ∑ a, lineDer K n p (a, a)) v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [e]
  refine Voa.linearMap_ext (f := w'.energy) (g := (2 : K) • w.energy + ∑ a, lineDer K n p (a, a)) ?_
    (fun g m v _ hv => ?_) v
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Weight.energy_vac, lineDer_vac,
      smul_zero, Finset.sum_const_zero, add_zero]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply] at hv ⊢
    rw [w'.energy_op, hv, w.energy_op]
    have h1 : ∀ a : I, lineDer K n p (a, a) (Voa.op _ g m v) = Voa.op _ g m (lineDer K n p (a, a) v) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p (a, a) g) := fun a => by
      rw [lineDer_op, Parity.add_self, Parity.koszulSign_even_left, one_smul]
    -- the charge of the letter
    have h2 : ∑ a, Finsupp.linearCombination K (fun c => Voa.op (commOPE K (linePar n p)) c m v)
        (lineAct K n p (a, a) g) = ((w'.deg g m - 2 * w.deg g m : ℤ) : K) • Voa.op _ g m v := by
      rcases g with k | c | c
      · have e : w'.deg (.inl k) m - 2 * w.deg (.inl k) m = 0 := by
          change ((2 * (k + 1) : ℕ) : ℤ) - (2 : ℕ) * (m + 1) - 2 * (((k + 1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) = 0
          push_cast; ring
        rw [e, Int.cast_zero, zero_smul]
        exact Finset.sum_eq_zero fun a _ => map_zero _
      · have e : w'.deg (.inr (.inl c)) m - 2 * w.deg (.inr (.inl c)) m = -1 := by
          change ((1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1) - 2 * (((1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1)) = -1
          push_cast; ring
        rw [e, Finset.sum_eq_single c]
        · change Finsupp.linearCombination K _ (if c = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_left rfl, Parity.add_self, Parity.koszulSign_even_left, map_smul, Finsupp.linearCombination_single]
          push_cast
          module
        · intro a _ ha
          change Finsupp.linearCombination K _ (if a = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_right ha, map_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
      · have e : w'.deg (.inr (.inr c)) m - 2 * w.deg (.inr (.inr c)) m = 1 := by
          change ((2 * n + 1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1) - 2 * ((n : ℤ) - (1 : ℕ) * (m + 1)) = 1
          push_cast; ring
        rw [e, Finset.sum_eq_single c]
        · change Finsupp.linearCombination K _ (if c = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_left rfl, Finsupp.linearCombination_single]
          push_cast
          rfl
        · intro a _ ha
          change Finsupp.linearCombination K _ (if a = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_right ha, map_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
    simp only [h1, Finset.sum_add_distrib, h2, map_add, map_smul, map_sum]
    push_cast
    module

end Letters

/-! ### Tensor products with a representation -/

section Tensor

variable {K : Type*} [Field K] {J F : Type*} [AddCommGroup F] [Module K F]

/-- The component of a tensor in `(J →₀ K) ⊗ F` that belongs to the basis vector `i`. -/
def tensorCoord (i : J) : (J →₀ K) ⊗[K] F →ₗ[K] F :=
  (TensorProduct.lid K F).toLinearMap ∘ₗ (Finsupp.lapply i).rTensor F

/-- The components of a pure tensor. -/
theorem tensorCoord_tmul (i : J) (u : J →₀ K) (f : F) : tensorCoord i (u ⊗ₜ[K] f) = u i • f := rfl

/-- The operator that multiplies the basis vector `j` by the integer `k j`. -/
def wtOp (K : Type*) [Field K] (k : J → ℤ) : Module.End K (J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single j (k j : K)

/-- The diagonal operator multiplies the coordinates by the integers `k j`. -/
theorem wtOp_apply (k : J → ℤ) (u : J →₀ K) (i : J) : wtOp K k u i = k i * u i := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single j c =>
    rw [wtOp, Finsupp.linearCombination_single, Finsupp.smul_apply]
    by_cases h : j = i
    · subst h; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), smul_zero, mul_zero]

/-- A tensor is zero if all its components vanish. -/
theorem eq_zero_of_tensorCoord {z : (J →₀ K) ⊗[K] F} (h : ∀ i, tensorCoord i z = 0) : z = 0 := by
  classical
  refine (TensorProduct.finsuppScalarLeft K F J).map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
  rw [TensorProduct.finsuppScalarLeft_apply]
  exact h i

end Tensor

section Operators

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] (n : ℕ) {p : I → Parity} {J : Type*}

/-- **The action of `𝔤𝔩(M|L)` on `τ ⊗ F`**, where `F` is the algebra of the letters: a matrix unit acts by
`E (u ⊗ f) = E u ⊗ f + (-1)^{|E||u|} u ⊗ E f`. -/
def lineOp (τ : GlRep K p J) (x : I × I) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (τ.op x) LinearMap.id + TensorProduct.map (τ.signOp (p x.1 + p x.2)) (lineDer K n p x)

/-- The action of a matrix unit on a pure tensor. -/
theorem lineOp_tmul (τ : GlRep K p J) (x : I × I) (u : J →₀ K) (f : LineFree K n p) : lineOp n τ x (u ⊗ₜ f) =
    τ.op x u ⊗ₜ f + τ.signOp (p x.1 + p x.2) u ⊗ₜ lineDer K n p x f := rfl

variable (p) in
/-- **The operator of the weight on `(J →₀ K) ⊗ F`**, where the basis vector `j` has the weight `k j`, and the letters
have the weights `lineWeight`. -/
def lineEnergy (k : J → ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (wtOp K k) LinearMap.id + TensorProduct.map LinearMap.id (lineWeight K n p).energy

omit [DecidableEq I] in
/-- The operator of the weight on a pure tensor. -/
theorem lineEnergy_tmul (k : J → ℤ) (u : J →₀ K) (f : LineFree K n p) :
    lineEnergy n p k (u ⊗ₜ f) = wtOp K k u ⊗ₜ f + u ⊗ₜ (lineWeight K n p).energy f := rfl

omit [DecidableEq I] in
/-- The operator of the weight in components: it acts on the component of the basis vector `i` as the operator of the
weight on `F`, plus the number `k i`. -/
theorem tensorCoord_lineEnergy (k : J → ℤ) (i : J) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    tensorCoord i (lineEnergy n p k z) = (k i : K) • tensorCoord i z + (lineWeight K n p).energy (tensorCoord i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul u f => rw [lineEnergy_tmul, map_add, tensorCoord_tmul, tensorCoord_tmul, tensorCoord_tmul, wtOp_apply,
      map_smul, mul_smul]

/-- The action of a diagonal matrix unit in components: `E_aa` acts on the component of the basis vector `i` as on `F`,
plus the number `wt_i(a)`. -/
theorem tensorCoord_lineOp_diag (τ : GlRep K p J) (a : I) (i : J) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    tensorCoord i (lineOp n τ (a, a) z) =
      (τ.wt i a : K) • tensorCoord i z + lineDer K n p (a, a) (tensorCoord i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul u f =>
    rw [lineOp_tmul, map_add, tensorCoord_tmul, tensorCoord_tmul, tensorCoord_tmul, Parity.add_self, τ.signOp_even,
      τ.op_diag_apply, map_smul, mul_smul]

/-! ### The spaces of the equivariant families -/

section Families

variable {J' T : Type*} [AddCommGroup T] [Module K T]

omit [Algebra ℚ K] in
/-- **Equivariant families of a given weight.** Let `O x` be operators on a space `T` for the matrix units `x` of
`𝔤𝔩(M|L)`, and let `E` be a further operator. An element of this space is a family `Φ` of vectors of `T`, indexed by the
basis of a representation `σ`, with `O_x Φ_j = ∑_i σ(x)_{ij} Φ_i` for all `x` and with `E Φ_j = w Φ_j`. -/
def weightFamilies (O : I × I → Module.End K T) (E : Module.End K T) (σ : GlRep K p J') (w : ℤ) :
    Submodule K (J' → T) where
  carrier := {Φ | (∀ x j, O x (Φ j) = Finsupp.linearCombination K Φ (σ.act x j)) ∧ ∀ j, E (Φ j) = (w : K) • Φ j}
  zero_mem' := ⟨fun x j => by simp, fun j => by simp⟩
  add_mem' := by
    rintro Φ Φ' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun x j => ?_, fun j => by rw [Pi.add_apply, map_add, h2, h2', smul_add]⟩
    rw [Pi.add_apply, map_add, h1, h1']
    simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  smul_mem' := by
    rintro c Φ ⟨h1, h2⟩
    refine ⟨fun x j => ?_, fun j => by rw [Pi.smul_apply, map_smul, h2, smul_comm]⟩
    rw [Pi.smul_apply, map_smul, h1]
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]

omit [Algebra ℚ K] in
/-- The space of the families is an additive group. -/
instance (O : I × I → Module.End K T) (E : Module.End K T) (σ : GlRep K p J') (w : ℤ) :
    AddCommGroup (weightFamilies O E σ w) := Submodule.addCommGroup _

end Families

variable {J' : Type*} (τ : GlRep K p J) (k : J → ℤ) (σ : GlRep K p J')

/-- **The equivariant maps of the weight `w`** from a representation `σ` of `𝔤𝔩(M|L)` to `τ ⊗ F`, where `F` is the
algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. An element is a family `Φ` of vectors in `τ ⊗ F`, indexed by the
basis of `σ`, with `E_x Φ_j = ∑_i σ(x)_{ij} Φ_i` for all matrix units `x`. The basis vector `j` of `τ` has the weight
`k j`, and the letters have the weights `lineWeight`. All vectors `Φ_j` have the weight `w`. -/
abbrev lineInv (w : ℤ) :=
  weightFamilies (T := (J →₀ K) ⊗[K] LineFree K n p) (lineOp n τ) (lineEnergy n p k) σ w

variable {n τ k σ}

/-- The elements of `lineInv`. -/
theorem mem_lineInv {w : ℤ} {Φ : J' → (J →₀ K) ⊗[K] LineFree K n p} : Φ ∈ lineInv n τ k σ w ↔
    (∀ x j, lineOp n τ x (Φ j) = Finsupp.linearCombination K Φ (σ.act x j)) ∧
      ∀ j, lineEnergy n p k (Φ j) = (w : K) • Φ j := Iff.rfl

/-- The components of an element of `lineInv` have definite weights: the component of `Φ_j` that belongs to the basis
vector `i` of `τ` has the weight `w - k i`. -/
theorem energy_tensorCoord {w : ℤ} {Φ : J' → (J →₀ K) ⊗[K] LineFree K n p} (h : Φ ∈ lineInv n τ k σ w) (j : J')
    (i : J) : (lineWeight K n p).energy (tensorCoord i (Φ j)) = ((w - k i : ℤ) : K) • tensorCoord i (Φ j) := by
  have h1 := congrArg (tensorCoord i) (h.2 j)
  rw [tensorCoord_lineEnergy, map_smul] at h1
  rw [eq_sub_of_add_eq' h1, ← sub_smul, Int.cast_sub]

/-- The components of an element of `lineInv` have definite charges: on the component of `Φ_j` that belongs to the basis
vector `i` of `τ`, the matrix unit `E_aa` acts as the number `wt_j(a) - wt_i(a)`, the difference of the weights of `σ`
and `τ`. -/
theorem lineDer_tensorCoord {w : ℤ} {Φ : J' → (J →₀ K) ⊗[K] LineFree K n p} (h : Φ ∈ lineInv n τ k σ w) (j : J')
    (i : J) (a : I) : lineDer K n p (a, a) (tensorCoord i (Φ j)) =
      ((σ.wt j a - τ.wt i a : ℤ) : K) • tensorCoord i (Φ j) := by
  have h1 := congrArg (tensorCoord i) (h.1 (a, a) j)
  rw [tensorCoord_lineOp_diag, σ.act_diag, Finsupp.linearCombination_single, map_smul] at h1
  rw [eq_sub_of_add_eq' h1, ← sub_smul, Int.cast_sub]

/-- **There are no elements of negative weight**, if the weights `k j` are not negative. -/
theorem lineInv_eq_bot (hk : ∀ j, 0 ≤ k j) {w : ℤ} (hw : w < 0) : lineInv n τ k σ w = ⊥ := by
  have : CharZero K := algebraRat.charZero K
  refine (Submodule.eq_bot_iff _).mpr fun Φ h => funext fun j => eq_zero_of_tensorCoord fun i => ?_
  have h1 := Module.End.mem_eigenspace_iff.mpr (energy_tensorCoord h j i)
  rw [(lineWeight K n p).eigenspace_eq_bot fun m hm => ?_] at h1
  · exact (Submodule.mem_bot K).mp h1
  · have h2 : (m : ℤ) = w - k i := by exact_mod_cast hm
    have := hk i
    omega

/-- **The spaces `lineInv` are finite dimensional**, if the bases of `τ` and `σ` are finite. -/
instance finite_lineInv [Finite I] [Finite J] [Finite J'] (w : ℤ) : Module.Finite K (lineInv n τ k σ w) := by
  have : CharZero K := algebraRat.charZero K
  have := Fintype.ofFinite I
  -- the components have definite weights for the positive weights `lineWeight'`
  let e : J' → J → ℤ := fun j i => 2 * (w - k i) + ∑ a, (σ.wt j a - τ.wt i a)
  have h1 : ∀ Φ ∈ lineInv n τ k σ w, ∀ j i, tensorCoord i (Φ j) ∈
      Module.End.eigenspace (lineWeight' K n p).energy (e j i : K) := fun Φ h j i => by
    rw [Module.End.mem_eigenspace_iff, energy'_eq, energy_tensorCoord h,
      Finset.sum_congr rfl fun a _ => lineDer_tensorCoord h j i a, ← Finset.sum_smul, smul_smul, ← add_smul]
    congr 1
    simp only [e]
    push_cast
    rfl
  have h2 : ∀ j i, Module.Finite K (Module.End.eigenspace (lineWeight' K n p).energy (e j i : K)) := fun j i => by
    by_cases h : ∃ m : ℕ, (m : ℤ) = e j i
    · obtain ⟨m, hm⟩ := h
      rw [← hm, Int.cast_natCast]
      refine (lineWeight' K n p).finite_wtSpace ?_ Nat.two_pos m
      rintro (a | a | a)
      · exact Nat.mul_pos two_pos (Nat.succ_pos _)
      · exact Nat.one_pos
      · exact Nat.succ_pos _
    · rw [(lineWeight' K n p).eigenspace_eq_bot fun m hm => h ⟨m, by exact_mod_cast hm⟩]
      infer_instance
  let f : lineInv n τ k σ w →ₗ[K] ∀ j i, Module.End.eigenspace (lineWeight' K n p).energy (e j i : K) :=
    LinearMap.pi fun j => LinearMap.pi fun i => LinearMap.codRestrict _
      (tensorCoord i ∘ₗ LinearMap.proj j ∘ₗ (lineInv n τ k σ w).subtype) fun Φ => h1 Φ.1 Φ.2 j i
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).mpr fun Φ hΦ => Subtype.ext (funext fun j =>
    eq_zero_of_tensorCoord fun i => ?_))
  exact congrArg Subtype.val (congrFun (congrFun hΦ j) i)

end Operators

end W1Infinity.BRST
