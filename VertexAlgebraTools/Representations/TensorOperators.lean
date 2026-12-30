module

public import VertexAlgebraTools.Representations.PolynomialRepresentations

import Mathlib.Tactic.Abel

/-!
# Tensors as products of operators

Let `V` be a representation of `𝔤𝔩(M|L)` with the basis `e_a`, `a ∈ I`, and let `ω a m` be operators on a vector space
`M`, for `a ∈ I` and integers `m`. For example, `ω a m` is the multiplication by a letter `x_a₍ₘ₎`, and the letters
`x_a` transform as the basis vectors of `V`. The tensor `e_{a_r} ⊗ ⋯ ⊗ e_{a_1}` in the tensor power `V^(⊗ r)` defines
the product of operators

    ω_{a_r}₍₋ᵣ₎ ⋯ ω_{a_1}₍₋₁₎.

* `powOp ω r`: **the linear map from the tensor power to the operators on `M`** that is given by these products.
* `powOp_equivariant`: this map is equivariant, if the operators `ω a m` transform as the basis vectors of `V`.
* `GlRep.TensorIndex.All P r t`: all entries `a_i` of the index `t = (a_r, …, a_1)` of a basis vector of a tensor power
  have the property `P`. `all_of_wt_eq_zero`: for the tensor powers of the defining representation and of its dual this
  can be checked with the weights.
* `eq_zero_of_sum_powOp`: **different products of operators are linearly independent.** Suppose that there are
  derivatives with respect to the operators `ω a m` for the indices `a` with a property `P`. Let
  `∑_l t_l(w_l) = 0`, where the `t_l` are tensors and the `w_l` are linearly independent vectors that are annihilated by
  all these derivatives. Then the coordinates of the tensors `t_l` vanish for all basis vectors
  `e_{a_r} ⊗ ⋯ ⊗ e_{a_1}` whose entries `a_i` have the property `P`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE
open GlRep (TensorIndex)

/-! ### Products of operators -/

section Operators

variable {K : Type*} [Field K] {I : Type*} {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- **The product of operators** `ω_{a_r}₍₋ᵣ₎ ⋯ ω_{a_1}₍₋₁₎` for the index `(a_r, (…, (a_1, ())))` of a basis vector
of a tensor power. -/
def wordOp (ω : I → ℤ → Module.End K M) : (r : ℕ) → TensorIndex I r → Module.End K M
  | 0, _ => 1
  | r + 1, t => ω t.1 (-((r : ℤ) + 1)) * wordOp ω r t.2

/-- **Tensors as operators**: the linear map that maps the basis vectors of the tensor power to the products of
operators. -/
def powOp (ω : I → ℤ → Module.End K M) (r : ℕ) : (TensorIndex I r →₀ K) →ₗ[K] Module.End K M :=
  Finsupp.linearCombination K (wordOp ω r)

variable (ω : I → ℤ → Module.End K M)

/-- The operator of a multiple of a basis vector. -/
theorem powOp_single (r : ℕ) (t : TensorIndex I r) (c : K) (z : M) :
    powOp ω r (Finsupp.single t c) z = c • wordOp ω r t z := by
  rw [powOp, Finsupp.linearCombination_single]; rfl

/-- The operator of a tensor without factors is the multiplication by a number. -/
private theorem powOp_zero (t : TensorIndex I 0 →₀ K) (z : M) : powOp ω 0 t z = t .unit • z := by
  have h : t = Finsupp.single (PUnit.unit : TensorIndex I 0) (t .unit) :=
    Finsupp.ext fun i => (Finsupp.single_eq_same (a := (PUnit.unit : TensorIndex I 0))).symm
  exact (congrArg (fun t => powOp ω 0 t z) h).trans (powOp_single ω 0 _ _ z)

/-- The linear map `powOp` for `r + 1` factors, on the space with the basis `I × TensorIndex I r`. -/
private def succOp (r : ℕ) : (I × TensorIndex I r →₀ K) →ₗ[K] Module.End K M := powOp ω (r + 1)

/-- The operator of a tensor `u ⊗ v`, where `u` is a vector of the first factor. -/
private theorem succOp_pair (r : ℕ) (u : I →₀ K) (v : TensorIndex I r →₀ K) (z : M) : succOp ω r (coordTensor u v) z =
    Finsupp.linearCombination K (fun a => ω a (-((r : ℤ) + 1)) (powOp ω r v z)) u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [coordTensor_zero_left, map_zero, map_zero, LinearMap.zero_apply]
  | add u u' h h' => rw [coordTensor_add_left, map_add, LinearMap.add_apply, h, h', map_add]
  | single a c =>
    rw [Finsupp.linearCombination_single]
    induction v using Finsupp.induction_linear with
    | zero => rw [coordTensor_zero_right, map_zero, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
    | add v v' h h' =>
        rw [coordTensor_add_right, map_add, LinearMap.add_apply, h, h', map_add, LinearMap.add_apply, map_add, smul_add]
    | single t d =>
      rw [coordTensor_single, powOp_single, map_smul, smul_smul]
      exact powOp_single ω (r + 1) (a, t) (c * d) z

variable {ω}

/-- **Maps that commute with the operators** commute with the products of operators. -/
theorem map_powOp {ω' : I → ℤ → Module.End K M'} {κ : M →ₗ[K] M'} (h : ∀ a m z, m < 0 → κ (ω a m z) = ω' a m (κ z))
    (r : ℕ) (t : TensorIndex I r →₀ K) (z : M) : κ (powOp ω r t z) = powOp ω' r t (κ z) := by
  have h1 : ∀ (r : ℕ) (t : TensorIndex I r), κ (wordOp ω r t z) = wordOp ω' r t (κ z) := fun r => by
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih => exact fun t => (h _ _ _ (by omega)).trans (congrArg _ (ih t.2))
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single t c => rw [powOp_single, powOp_single, map_smul, h1]

/-- A subspace that is stable under the operators is stable under the products of operators. -/
theorem powOp_mem {S : Submodule K M} (h : ∀ a m, m < 0 → ∀ z ∈ S, ω a m z ∈ S) (r : ℕ) (t : TensorIndex I r →₀ K)
    {z : M} (hz : z ∈ S) : powOp ω r t z ∈ S := by
  have h1 : ∀ (r : ℕ) (t : TensorIndex I r), wordOp ω r t z ∈ S := fun r => by
    induction r with
    | zero => exact fun _ => hz
    | succ r ih => exact fun t => h _ _ (by omega) _ (ih t.2)
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add t t' h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | single t c => rw [powOp_single]; exact S.smul_mem c (h1 r t)

/-- **The products of operators are equivariant.** Let `E` be an operator on `M` whose supercommutators with the
operators `ω a m` are given by the action of the matrix unit `E_x` on the basis vectors `a` of the representation `V`.
Then `E(t(z)) = (E_x t)(z) + (-1)^{|x||t|} t(E z)` for the tensors `t` in the tensor powers of `V`. -/
theorem powOp_equivariant [DecidableEq I] {p : I → Parity} {V : GlRep K p I} {x : I × I} {E : Module.End K M}
    (h : ∀ a m z, m < 0 → E (ω a m z) = Parity.koszulSign K (p x.1 + p x.2) (V.par a) • ω a m (E z) +
      Finsupp.linearCombination K (fun c => ω c m z) (V.act x a)) (r : ℕ) (t : TensorIndex I r →₀ K) (z : M) :
    E (powOp ω r t z) = powOp ω r ((V.tensorPower r).op x t) z +
      powOp ω r ((V.tensorPower r).signOp (p x.1 + p x.2) t) (E z) := by
  induction r with
  | zero =>
    have h1 : (V.tensorPower 0).op x t = 0 := GlRep.zeroAction_op K p _ x t
    have h2 : (V.tensorPower 0).signOp (p x.1 + p x.2) t = t := GlRep.zeroAction_signOp K p _ t
    rw [h1, h2, map_zero, LinearMap.zero_apply, zero_add, powOp_zero, powOp_zero, map_smul]
  | succ r ih =>
    -- both sides are linear in the tensor
    let L (T : Module.End K (I × TensorIndex I r →₀ K)) (z : M) : (I × TensorIndex I r →₀ K) →ₗ[K] M :=
      LinearMap.applyₗ (R := K) z ∘ₗ succOp ω r ∘ₗ T
    refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := E ∘ₗ L LinearMap.id z)
      (ψ := L ((V.tensor (V.tensorPower r)).op x) z + L ((V.tensor (V.tensorPower r)).signOp (p x.1 + p x.2)) (E z))
      fun ⟨a, i⟩ c => ?_) t
    have h1 : Finsupp.single (a, i) c = coordTensor (Finsupp.single a (1 : K)) (Finsupp.single i c) := by
      rw [coordTensor_single, one_mul]
    rw [h1]
    generalize Finsupp.single i c = v
    change E (succOp ω r (coordTensor (Finsupp.single a 1) v) z) =
      succOp ω r ((V.tensor (V.tensorPower r)).op x (coordTensor (Finsupp.single a 1) v)) z +
        succOp ω r ((V.tensor (V.tensorPower r)).signOp (p x.1 + p x.2) (coordTensor (Finsupp.single a 1) v)) (E z)
    rw [GlRep.tensor_op, GlRep.tensor_signOp, map_add, LinearMap.add_apply, succOp_pair, succOp_pair, succOp_pair,
      succOp_pair, GlRep.signOp_single, mul_one, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, h _ _ _ (by omega), ih, map_add, smul_add,
      GlRep.op_single, one_smul]
    abel

end Operators

/-! ### Derivatives -/

section Derivatives

/-- All entries of the index of a basis vector of a tensor power have the property `P`. -/
def GlRep.TensorIndex.All {I : Type*} (P : I → Prop) : (r : ℕ) → TensorIndex I r → Prop
  | 0, _ => True
  | r + 1, t => P t.1 ∧ GlRep.TensorIndex.All P r t.2

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {M : Type*} [AddCommGroup M] [Module K M]
  {ω : I → ℤ → Module.End K M} {P : I → Prop} {D : I → ℤ → Module.End K M} {s : I → I → K}
  (hD : ∀ b, P b → ∀ k a m z, m < 0 → D b k (ω a m z) = (if a = b ∧ m = k then z else 0) + s b a • ω a m (D b k z))

include hD in
/-- The derivative with respect to an operator that does not occur in a product. -/
private theorem deriv_wordOp {b : I} (hb : P b) {w : M} (hw : ∀ k, D b k w = 0) (r : ℕ) (t : TensorIndex I r) {k : ℤ}
    (hk : k < -r) : D b k (wordOp ω r t w) = 0 := by
  induction r with
  | zero => exact hw k
  | succ r ih =>
    change D b k (ω t.1 (-((r : ℤ) + 1)) (wordOp ω r t.2 w)) = 0
    rw [hD b hb k _ _ _ (by omega), ih t.2 (by push_cast at hk ⊢; omega), map_zero, smul_zero, add_zero]
    exact ite_eq_right fun h => by have := h.2; push_cast at hk; omega

/-- The tensors `t_b` in the decomposition `t = ∑_b e_b ⊗ t_b`. -/
private def tensorPart (b : I) (r : ℕ) : (I × TensorIndex I r →₀ K) →ₗ[K] (TensorIndex I r →₀ K) :=
  Finsupp.lcomapDomain (Prod.mk b) (Prod.mk_right_injective b)

omit [DecidableEq I] in
private theorem tensorPart_single [DecidableEq I] (b a : I) (r : ℕ) (i : TensorIndex I r) (c : K) :
    tensorPart b r (Finsupp.single (a, i) c) = if a = b then Finsupp.single i c else 0 := by
  classical
  ext i'
  change (Finsupp.single (a, i) c) (b, i') = _
  split_ifs with h
  · subst h
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact ite_congr (propext (Prod.mk_right_injective a).eq_iff) (fun _ => rfl) fun _ => rfl
  · exact Finsupp.single_eq_of_ne fun h' => h (congrArg Prod.fst h').symm

include hD in
/-- The derivative with respect to the last operator of a product removes this operator. -/
private theorem deriv_powOp {b : I} (hb : P b) {w : M} (hw : ∀ k, D b k w = 0) (r : ℕ)
    (t : I × TensorIndex I r →₀ K) :
    D b (-((r : ℤ) + 1)) (succOp ω r t w) = powOp ω r (tensorPart b r t) w := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext
    (φ := D b (-((r : ℤ) + 1)) ∘ₗ LinearMap.applyₗ (R := K) w ∘ₗ succOp ω r)
    (ψ := LinearMap.applyₗ (R := K) w ∘ₗ powOp ω r ∘ₗ tensorPart b r) fun ⟨a, i⟩ c => ?_) t
  change D b _ (succOp ω r (Finsupp.single (a, i) c) w) = powOp ω r (tensorPart b r (Finsupp.single (a, i) c)) w
  rw [show succOp ω r (Finsupp.single (a, i) c) w = c • ω a (-((r : ℤ) + 1)) (wordOp ω r i w) from
    powOp_single ω (r + 1) (a, i) c w, map_smul, hD b hb _ _ _ _ (by omega),
    deriv_wordOp hD hb hw r i (by omega), map_zero, smul_zero, add_zero, tensorPart_single]
  by_cases h : a = b
  · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h, powOp_single]
  · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h, smul_zero, map_zero, LinearMap.zero_apply]

include hD in
/-- **Products of different operators are linearly independent.** Suppose that the operators `D b k` satisfy the
Leibniz rule of a derivative with respect to `ω b k`, for the indices `b` with the property `P`. Let `w_l`, `l ∈ S`,
be linearly independent vectors that are annihilated by all these operators, and let `t_l` be tensors with
`∑_l t_l(w_l) = 0`. Then the coordinates of `t_l` vanish for all basis vectors whose entries have the property `P`. -/
theorem eq_zero_of_sum_powOp {L : Type*} {S : Finset L} {w : L → M}
    (hw : ∀ c : L → K, ∑ l ∈ S, c l • w l = 0 → ∀ l ∈ S, c l = 0) (hw0 : ∀ l ∈ S, ∀ b, P b → ∀ k, D b k (w l) = 0)
    (r : ℕ) (t : L → TensorIndex I r →₀ K) (h : ∑ l ∈ S, powOp ω r (t l) (w l) = 0) :
    ∀ l ∈ S, ∀ i, TensorIndex.All P r i → t l i = 0 := by
  induction r with
  | zero =>
    simp only [powOp_zero] at h
    exact fun l hl i _ => hw (fun l => t l .unit) h l hl
  | succ r ih =>
    rintro l hl ⟨b, i⟩ ⟨hb, hi⟩
    refine ih (fun l => tensorPart b r (t l)) ?_ l hl i hi
    have h1 := congrArg (D b (-((r : ℤ) + 1))) h
    rw [map_sum, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun l hl => (deriv_powOp hD hb (hw0 l hl b hb) r (t l)).symm

end Derivatives

/-! ### Weights -/

section Weights

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity}

/-- **The weights of the tensor powers** of a representation whose basis vectors `a ∈ I` have the weights `ε e_a`, for
a sign `ε`: they have the sign `ε`, and if the weight vanishes for all indices without the property `P`, then all
entries of the index of the basis vector have the property `P`. -/
theorem all_of_wt_eq_zero {V : GlRep K p I} {ε : ℤ} (hV : ∀ a b, ε * V.wt a b = if a = b then 1 else 0) {P : I → Prop}
    (r : ℕ) (t : TensorIndex I r) : (∀ b, 0 ≤ ε * (V.tensorPower r).wt t b) ∧
      ((∀ b, ¬P b → (V.tensorPower r).wt t b = 0) → TensorIndex.All P r t) := by
  induction r with
  | zero => exact ⟨fun b => (mul_zero ε).ge, fun _ => trivial⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih t.2
    have h3 : ∀ b, (V.tensorPower (r + 1)).wt t b = V.wt t.1 b + (V.tensorPower r).wt t.2 b := fun _ => rfl
    have h4 : ∀ b, 0 ≤ ε * V.wt t.1 b := fun b => by rw [hV]; split_ifs <;> decide
    refine ⟨fun b => by rw [h3, mul_add]; exact add_nonneg (h4 b) (h1 b), fun h => ?_⟩
    -- two numbers with the same sign and the sum zero are zero
    have h5 : ∀ b, ¬P b → ε * V.wt t.1 b = 0 ∧ ε * (V.tensorPower r).wt t.2 b = 0 := fun b hb => by
      have h6 : ε * V.wt t.1 b + ε * (V.tensorPower r).wt t.2 b = 0 := by rw [← mul_add, ← h3, h b hb, mul_zero]
      have h7 := h4 b
      have h8 := h1 b
      omega
    have hε : ε ≠ 0 := fun h0 => by
      have h6 := hV t.1 t.1
      rw [h0, zero_mul, ite_eq_left rfl] at h6
      exact absurd h6 (by decide)
    refine ⟨by_contra fun hb => ?_, h2 fun b hb => (mul_eq_zero.mp (h5 b hb).2).resolve_left hε⟩
    have h6 := (h5 _ hb).1
    rw [hV, ite_eq_left rfl] at h6
    exact absurd h6 (by decide)

end Weights

end VertexAlgebraTools
