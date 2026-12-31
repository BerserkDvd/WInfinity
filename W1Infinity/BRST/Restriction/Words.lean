module

public import VertexAlgebraTools.IndexCalculus.ZeroCriterion
public import W1Infinity.BRST.Restriction.Homomorphism

import Mathlib.Algebra.CharP.Algebra

/-!
# The restriction of words

Let the set of indices `I` be the union of the blocks `I₁` (indices `b`, `c`) and `I₂` (indices `i`, `j`). This file
computes the restriction of a word in the currents and pairs with indices in `I`, that is, its image under the
homomorphism to the free fields, followed by the projection `π` that annihilates the free pairs. If the currents `A_ib`
stand on the left of all other letters, the rule is:

1. a word with a current `A_bi` has the restriction zero;
2. every current `A_ib` is replaced by `-y_i x_b`;
3. the other letters are read as fields of the two blocks.

This is similar to the Harish-Chandra projection. `restrictWord` is the rule for words, and `restrictTerm` is the rule
for words with coefficients and sums over indices. The results are formulas of the calculus for operator products.

`restrictOK e e'` is a test by calculation. If it is true, then the restriction of the vector with the formula `e` is
the vector with the formula `e'` in the fields of the two blocks (`restrict_val`). The test brings `e` to its normal
form, in which the currents `A_ib` stand on the left, applies the rule to each term, and compares the result with `e'`.

*Proof of the rule.* The current `∑ s_bi a_ib` of the free pairs measures a charge: the fields `s_bi` have the charge
`1`, the fields `a_ib` the charge `-1`, and the fields of the blocks the charge zero. The projection `π` vanishes on
vectors of nonzero charge (`killPairs_charge`). Consider first a word without letters `A_ib`. Its image is a sum of
vectors `v` of charge `≥ 0`. The image of a letter is the field of one of the two blocks, or zero for `A_bi`, plus
terms `u` of positive charge and normal ordered products `u` of a field `s` and a field `a`. For these terms
`π(u₍ₘ₎v) = 0` if `m < 0` (`negligible`, `blockImage_sub_mem`). Finally the image of `A_ib` is
`(-1)^{|i|} a_ib - y_i x_b`, and `π` annihilates all vectors `a_ib₍ₘ₎v` with `m < 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools FreePairs VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly
  MatterFields
open scoped TensorProduct

/-! ### The charge of the free pairs -/

section Charge

variable {K : Type*} [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] [Fintype J] {q : J → Parity} {C : Type*}
  [AddCommGroup C] [Module K C] [VertexSuperAlgebra K C]

variable (K q C) in
/-- The charge: the zero mode of the current `∑ y_j x_j` of the free pairs. -/
private def charge : Module.End K (FreePairs K q ⊗[K] C) :=
  prod (𝕜 := K) 0 ((∑ j, bilinear K (Voa.gen (pairOPE K q)) (j, j)) ⊗ₜ vac (𝕜 := K))

variable (K q C) in
/-- The vectors of the charge `k`. -/
private def chargeSpace (k : ℤ) : Submodule K (FreePairs K q ⊗[K] C) := Module.End.eigenspace (charge K q C) (k : K)

private theorem mem_chargeSpace {k : ℤ} {v : FreePairs K q ⊗[K] C} :
    v ∈ chargeSpace K q C k ↔ charge K q C v = (k : K) • v := Module.End.mem_eigenspace_iff

private theorem charge_tmul (v : FreePairs K q) (c : C) : charge K q C (v ⊗ₜ c) =
    (∑ j, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K q)) (j, j)) v) ⊗ₜ c := by
  rw [charge, VertexAlgebraTools.tensor_prod_vac_right_tmul, map_sum, LinearMap.sum_apply]

/-- The field `y_j` has the charge `1`. -/
private theorem y_mem (j : J) : Voa.gen (pairOPE K q) (.inr j) ⊗ₜ[K] vac (𝕜 := K) ∈ chargeSpace K q C 1 := by
  rw [mem_chargeSpace, charge_tmul]
  have h : ∀ i, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K q)) (i, i)) (Voa.gen (pairOPE K q) (.inr j)) =
      if i = j then Voa.gen (pairOPE K q) (.inr i) else 0 := fun i => by
    simpa using bilinear_y (gen_hasOPE (pairOPE K q)) (i, i) j 0
  simp [h]

/-- The field `x_j` has the charge `-1`. -/
private theorem x_mem (j : J) : Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K) ∈ chargeSpace K q C (-1) := by
  rw [mem_chargeSpace, charge_tmul]
  have h : ∀ i, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K q)) (i, i)) (Voa.gen (pairOPE K q) (.inl j)) =
      if i = j then -Voa.gen (pairOPE K q) (.inl i) else 0 := fun i => by
    simpa using bilinear_x (gen_hasOPE (pairOPE K q)) (i, i) j 0
  simp [h, TensorProduct.neg_tmul]

/-- The vectors of the second factor have the charge zero. -/
private theorem inr_mem (c : C) : vac (𝕜 := K) ⊗ₜ[K] c ∈ chargeSpace K q C 0 := by
  rw [mem_chargeSpace, charge_tmul]
  simp [prod_vac_nonneg]

/-- **The charge is additive** for all products. -/
private theorem prod_mem_charge {j k l : ℤ} {x y : FreePairs K q ⊗[K] C} (hx : x ∈ chargeSpace K q C j)
    (hy : y ∈ chargeSpace K q C k) (hl : l = j + k) (n : ℤ) : prod (𝕜 := K) n x y ∈ chargeSpace K q C l := by
  have he : proj (𝕜 := K) Parity.even ((∑ j, bilinear K (Voa.gen (pairOPE K q)) (j, j)) ⊗ₜ[K] vac (𝕜 := K) (V := C)) =
      (∑ j, bilinear K (Voa.gen (pairOPE K q)) (j, j)) ⊗ₜ vac (𝕜 := K) := by
    refine ((VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := FreePairs K q) (W := C)).map_proj _ _).symm.trans
      (congrArg VertexAlgebraTools.tensorInlHom ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := bilinear_homog (gen_hasOPE (pairOPE K q)) (j, j)
    rwa [Parity.add_self] at this
  subst hl
  rw [mem_chargeSpace] at hx hy ⊢
  refine (VertexAlgebraTools.even_deriv he n x y).trans ?_
  change prod (𝕜 := K) n (charge K q C x) y + prod (𝕜 := K) n x (charge K q C y) = _
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, ← add_smul, Int.cast_add]

/-- The projection vanishes on vectors of nonzero charge. -/
private theorem killPairs_charge {k : ℤ} (hk : k ≠ 0) {x : FreePairs K q ⊗[K] C} (hx : x ∈ chargeSpace K q C k) :
    killPairs q x = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h : killPairs q (charge K q C x) = 0 := by
    have e : (∑ j, bilinear K (Voa.gen (pairOPE K q)) (j, j)) ⊗ₜ[K] vac (𝕜 := K) (V := C) =
        ∑ j, prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) (.inr j) ⊗ₜ[K] vac (𝕜 := K))
          (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) := by
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ =>
        (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := FreePairs K q) (W := C)).map_prod (-1) _ _
    rw [charge, e, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => killPairs_normal q _ _ le_rfl x
  rw [mem_chargeSpace.mp hx, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk)

variable (K q C) in
/-- The sum of the spaces of charge `k ≥ 0`. -/
private def nonnegCharge : Submodule K (FreePairs K q ⊗[K] C) := ⨆ k : ℕ, chargeSpace K q C k

/-- The modes of a vector of charge `k ≥ 0` preserve `nonnegCharge`. -/
private theorem prod_mem_nonneg {k : ℕ} {x v : FreePairs K q ⊗[K] C} (hx : x ∈ chargeSpace K q C k)
    (hv : v ∈ nonnegCharge K q C) (m : ℤ) : prod (𝕜 := K) m x v ∈ nonnegCharge K q C := by
  induction hv using Submodule.iSup_induction' with
  | mem j v hv => exact Submodule.mem_iSup_of_mem (k + j) (prod_mem_charge hx hv (Nat.cast_add k j) m)
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw

variable (K q C) in
/-- **The vectors that do not contribute** to the projection of a product: for all vectors `v` of charge `≥ 0` the
products `x₍ₘ₎v` have charge `≥ 0`, and for `m < 0` the projection annihilates them. -/
private def negligible : Submodule K (FreePairs K q ⊗[K] C) where
  carrier := {x | ∀ v ∈ nonnegCharge K q C, ∀ m : ℤ,
    prod (𝕜 := K) m x v ∈ nonnegCharge K q C ∧ (m < 0 → killPairs q (prod (𝕜 := K) m x v) = 0)}
  zero_mem' v _ m := by
    rw [map_zero, LinearMap.zero_apply]
    exact ⟨zero_mem _, fun _ => map_zero _⟩
  add_mem' hx hy v hv m := by
    rw [map_add, LinearMap.add_apply]
    refine ⟨add_mem (hx v hv m).1 (hy v hv m).1, fun hm => ?_⟩
    rw [map_add, (hx v hv m).2 hm, (hy v hv m).2 hm, add_zero]
  smul_mem' c x hx v hv m := by
    rw [map_smul, LinearMap.smul_apply]
    refine ⟨Submodule.smul_mem _ _ (hx v hv m).1, fun hm => ?_⟩
    rw [map_smul, (hx v hv m).2 hm, smul_zero]

/-- A vector of positive charge does not contribute. -/
private theorem mem_negligible {k : ℕ} (hk : 0 < k) {x : FreePairs K q ⊗[K] C} (hx : x ∈ chargeSpace K q C k) :
    x ∈ negligible K q C := by
  refine fun v hv m => ⟨prod_mem_nonneg hx hv m, fun _ => ?_⟩
  induction hv using Submodule.iSup_induction' with
  | mem j v hv => exact killPairs_charge (k := k + j) (by omega) (prod_mem_charge hx hv rfl m)
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, add_zero]

/-- A normal ordered product of two generators of the pairs with the total charge zero does not contribute. -/
private theorem normal_mem_negligible {a b : J ⊕ J} (h : prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) a ⊗ₜ[K] vac (𝕜 := K))
    (Voa.gen (pairOPE K q) b ⊗ₜ[K] vac (𝕜 := K)) ∈ chargeSpace K q C 0) :
    prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) a ⊗ₜ[K] vac (𝕜 := K)) (Voa.gen (pairOPE K q) b ⊗ₜ[K] vac (𝕜 := K)) ∈
      negligible K q C :=
  fun v hv m => ⟨prod_mem_nonneg (k := 0) h hv m, fun hm => killPairs_normal q a b hm.le v⟩

/-- If `x` is the vector `1 ⊗ c` plus terms that do not contribute, then the projection replaces `x₍ₘ₎` by `c₍ₘ₎`. -/
private theorem killPairs_prod_of_sub_mem {x v : FreePairs K q ⊗[K] C} {c : C}
    (hx : x - vac (𝕜 := K) ⊗ₜ c ∈ negligible K q C) (hv : v ∈ nonnegCharge K q C) (m : ℤ) :
    prod (𝕜 := K) m x v ∈ nonnegCharge K q C ∧
      (m < 0 → killPairs q (prod (𝕜 := K) m x v) = prod (𝕜 := K) m c (killPairs q v)) := by
  have h := hx v hv m
  rw [map_sub, LinearMap.sub_apply] at h
  refine ⟨?_, fun hm => ?_⟩
  · simpa using add_mem h.1 (prod_mem_nonneg (k := 0) (inr_mem c) hv m)
  · rw [← killPairs_prod_inr, ← sub_eq_zero, ← map_sub]
    exact h.2 hm

end Charge

/-! ### The images of the letters -/

section Letters

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
  [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {Ψ : K} {C : Type*} [AddCommGroup C] [Module K C]
  [VertexSuperAlgebra K C] {τ : BlockGen I₁ I₂ → C}

/-- **The images of the letters different from `A_ib`** are the fields of the two blocks, or zero for `A_bi`, plus terms
that do not contribute. -/
private theorem blockImage_sub_mem {t : ℕ} (ht : t ≠ 1) {a b : Ix (I₁ ⊕ I₂)} (ha : GoodIx blockSort (splitSig.ls t) a)
    (hb : GoodIx blockSort (splitSig.rs t) b) :
    blockImage p₁ p₂ Ψ (freeFields K p₁ p₂ τ) t a b - vac (𝕜 := K) ⊗ₜ blockField τ t a b ∈
      negligible K (pairPar p₁ p₂) C := by
  -- the charges of the free fields
  have hA : ∀ i b, freeFields K p₁ p₂ τ (.inl (.inl (i, b))) ∈ chargeSpace K (pairPar p₁ p₂) C (-1) :=
    fun i b => x_mem (i, b)
  have hS : ∀ b i, freeFields K p₁ p₂ τ (.inl (.inr (i, b))) ∈ chargeSpace K (pairPar p₁ p₂) C 1 :=
    fun b i => y_mem (i, b)
  have hT : ∀ x, freeFields K p₁ p₂ τ (.inr x) ∈ chargeSpace K (pairPar p₁ p₂) C 0 := fun x => inr_mem _
  match t with
  | 0 => exact (not_goodIx_three ha).elim
  | 1 => exact absurd rfl ht
  | 2 =>
    obtain ⟨⟨b, rfl⟩, ⟨i, rfl⟩⟩ := And.intro (goodIx_one ha) (goodIx_two hb)
    have h0 : (vac (𝕜 := K) ⊗ₜ (0 : C) : FreePairs K (pairPar p₁ p₂) ⊗[K] C) = 0 := TensorProduct.tmul_zero _ _
    simp only [blockImage, blockField]
    rw [h0, sub_zero, ← prod_neg_two_vac]
    refine add_mem (add_mem (sub_mem (sub_mem (sum_mem fun j _ => ?_) (sum_mem fun c _ => ?_))
      (sum_mem fun j _ => sum_mem fun c _ => ?_)) (sum_mem fun j _ => sum_mem fun c _ => ?_)) ?_ <;>
        refine Submodule.smul_mem _ _ ?_
    · exact mem_negligible one_pos (prod_mem_charge (hS b j) (hT _) rfl _)
    · exact mem_negligible one_pos (prod_mem_charge (hT _) (hS c i) rfl _)
    · exact mem_negligible one_pos (prod_mem_charge (hS b j) (prod_mem_charge (hA j c) (hS c i) rfl _) rfl _)
    · exact mem_negligible two_pos (prod_mem_charge (hS b j) (prod_mem_charge (l := 1) (hT _)
        (prod_mem_charge (l := 1) (hT _) (hS c i) rfl _) rfl _) rfl _)
    · exact mem_negligible one_pos (prod_mem_charge (hS b i) (inr_mem (vac (𝕜 := K))) rfl _)
  | 3 =>
    obtain ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ := And.intro (goodIx_one ha) (goodIx_one hb)
    simp only [blockImage]
    rw [add_sub_assoc, add_sub_right_comm]
    refine add_mem ((congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)) (sub_mem ?_ ?_)
    · exact sum_mem fun i _ => normal_mem_negligible (prod_mem_charge (hS b i) (hA i c) rfl _)
    · exact sum_mem fun i _ => Submodule.smul_mem _ _ (mem_negligible one_pos (prod_mem_charge (hS b i)
        (prod_mem_charge (hT _) (hT _) rfl _) rfl _))
  | 4 =>
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.intro (goodIx_two ha) (goodIx_two hb)
    simp only [blockImage]
    rw [add_sub_right_comm, sub_right_comm]
    refine add_mem (sub_mem ((congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)) ?_) ?_
    · exact sum_mem fun b _ => Submodule.smul_mem _ _
        (normal_mem_negligible (prod_mem_charge (hA i b) (hS b j) rfl _))
    · exact sum_mem fun b _ => Submodule.smul_mem _ _ (mem_negligible one_pos (prod_mem_charge (hT _)
        (prod_mem_charge (hT _) (hS b j) rfl _) rfl _))
  | 5 =>
    obtain ⟨b, rfl⟩ := goodIx_one ha
    simp only [blockImage]
    rw [add_sub_right_comm]
    exact add_mem ((congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)) (sum_mem fun i _ =>
      Submodule.smul_mem _ _ (mem_negligible one_pos (prod_mem_charge (hS b i) (hT _) rfl _)))
  | 6 =>
    obtain ⟨b, rfl⟩ := goodIx_one hb
    exact (congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)
  | 7 =>
    obtain ⟨i, rfl⟩ := goodIx_two ha
    exact (congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)
  | 8 =>
    obtain ⟨i, rfl⟩ := goodIx_two hb
    simp only [blockImage]
    rw [sub_right_comm]
    exact sub_mem ((congrArg (· ∈ _) (sub_self _)).mpr (zero_mem _)) (sum_mem fun b _ =>
      Submodule.smul_mem _ _ (mem_negligible one_pos (prod_mem_charge (hT _) (hS b i) rfl _)))
  | n + 9 => exact (not_goodIx_three ha).elim

end Letters

/-! ### The rule -/

/-- **The restriction of a word** in currents and pairs, as a formula in the fields of the two blocks: a word with a
current `A_bi` has the restriction zero, every current `A_ib` is replaced by `-y_i x_b`, and the other letters are read
as fields of the two blocks. -/
def restrictWord : List Op → Expr
  | [] => .vac
  | o :: A =>
    if o.ty = 1 then .mul o.md (.scale [(-1, [])] (.mul (-1) (.gen 7 o.l 0) (.gen 6 0 o.r))) (restrictWord A)
    else if o.ty = 2 then .scale [] .vac else .mul o.md (.gen o.ty o.l o.r) (restrictWord A)

/-- The test whether the word consists of creation operators with admissible labels, and the currents `A_ib` stand on
the left. -/
def wordOK (ctx : List (ℕ × ℕ)) : List Op → Bool
  | [] => true
  | o :: A => wordOK ctx A &&
      (decide (o.md < 0) && (okOp splitSig ctx o && (decide (o.ty = 1) || A.all fun o' => o'.ty ≠ 1)))

/-- The formula for the sum over the labels `lab` of a multiple of the restriction of a word. -/
def restrictSum (t : Term) (lab : List (ℕ × ℕ)) : Expr :=
  lab.foldr (fun z e => .sum z.1 z.2 e) (t.cf • .sign t.sg (.delta t.dl (restrictWord t.ops)))

/-- **The restriction of a term**, as a formula in the fields of the two blocks. -/
def restrictTerm (t : Term) : Expr := restrictSum t t.lab

/-- The test whether `restrictTerm` can be applied. -/
def termOK (t : Term) : Bool := labOK t && wordOK t.lab.reverse t.ops

/-- **The test whether the restriction of `e` is `e'`**, where `e` is a formula in the currents and pairs with indices
in `I`, and `e'` is a formula in the fields of the two blocks. -/
def restrictOK (e e' : Expr) : Bool :=
  match e.normal splitSig [] with
  | some L => L.all termOK &&
      (L.foldr (fun t f => restrictTerm t + f) (.scale [] .vac) - e').isZero blockSig []
  | none => false

section Rule

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
  [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {Ψ : K} {C : Type*}
  [AddCommGroup C] [Module K C] [VertexSuperAlgebra K C] {τ : BlockGen I₁ I₂ → C}

/-- The currents and pairs in `V^Ψ(𝔤𝔩(I)) ⊗ Sb(I)` as a realization of `splitSig`. -/
def splitReal (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) :
    Realization splitSig K (Matter p Ψ) (I₁ ⊕ I₂) :=
  Realization.ofHasOPE (models_split e Ψ hp) (fun _ => matterField (Sum.elim (matterCurr p Ψ) (matterPair p Ψ)) e)
    (by rintro (x | a | a) <;> simp [splitLab, matterField]) (fun _ _ _ => exists_splitLab e) (block_dims p₁ p₂ Ψ)
    (matter_hasOPE p Ψ)

variable (hτ : HasOPE (blockOPE p₁ p₂ Ψ) τ) (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

private theorem blockHom_field {t : ℕ} {a b : Ix (I₁ ⊕ I₂)} (ha : GoodIx blockSort (splitSig.ls t) a)
    (hb : GoodIx blockSort (splitSig.rs t) b) : blockHom hτ e hp ((splitReal (Ψ := Ψ) e hp).g t a b) =
      blockImage p₁ p₂ Ψ (freeFields K p₁ p₂ τ) t a b := by
  obtain ⟨x, hx⟩ := exists_splitLab e ha hb
  have h := blockHom_gen hτ e hp x
  rw [hx] at h
  rw [← h]
  congr 1
  rcases x with ⟨a', b'⟩ | a' | a' <;> obtain ⟨-, h2⟩ := Prod.mk.inj hx <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2 <;>
    simp [splitReal, Realization.ofHasOPE, matterField]

/-- **The rule for the restriction of a word is correct.** -/
private theorem restrictWord_sound {ctx : List (ℕ × ℕ)} {φ : ℕ → Ix (I₁ ⊕ I₂)} (hφ : Fits blockSort ctx φ) :
    ∀ A : List Op, wordOK ctx A = true →
      ((∀ o ∈ A, o.ty ≠ 1) → blockHom hτ e hp ((splitReal (Ψ := Ψ) e hp).wv φ A (vac (𝕜 := K))) ∈
        nonnegCharge K (pairPar p₁ p₂) C) ∧
      restrict hτ e hp ((splitReal (Ψ := Ψ) e hp).wv φ A (vac (𝕜 := K))) = (restrictWord A).val (blockReal hτ) φ
  | [], _ => by
    rw [Realization.wv_nil]
    refine ⟨fun _ => ?_, ?_⟩
    · rw [VertexAlgHom.map_vac]
      exact Submodule.mem_iSup_of_mem 0 (inr_mem _)
    · exact (congrArg (killPairs _) (blockHom hτ e hp).map_vac).trans (killPairs_inr _ _)
  | o :: A, hA => by
    rw [wordOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hA, hm, ho, h1⟩ := hA
    obtain ⟨ih1, ih2⟩ := restrictWord_sound hφ A hA
    -- the labels have values of the right sorts
    obtain ⟨hl, hr⟩ := (splitReal (Ψ := Ψ) e hp).good_of_okOp (lab := []) ⟨by simp, by simp⟩ (φ := φ) (ρ := φ)
      (mem_Env.mpr ⟨by simp, fun _ _ => rfl⟩) hφ ho
    have hX := blockHom_field hτ e hp hl hr
    rw [Realization.wv_cons]
    unfold Realization.opv
    change (_ → blockHom hτ e hp _ ∈ _) ∧ killPairs _ (blockHom hτ e hp _) = _
    change killPairs _ (blockHom hτ e hp _) = _ at ih2
    rw [VertexAlgHom.map_prod, hX]
    by_cases h : o.ty = 1
    · -- the letter `A_ib`
      refine ⟨fun h' => absurd h (h' o List.mem_cons_self), ?_⟩
      rw [h] at hl hr ⊢
      obtain ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ := And.intro (goodIx_two hl) (goodIx_one hr)
      have hyx : prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
          (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl b))))) = vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) (-1)
            (τ (.inr (.inr (.inr i)))) (τ (.inl (.inr (.inl b)))) :=
        ((VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂)) (W := C)).map_prod (-1) _ _).symm
      have h2 : (restrictWord (o :: A)).val (blockReal hτ) φ = prod (𝕜 := K) o.md
          (-prod (𝕜 := K) (-1) (τ (.inr (.inr (.inr i)))) (τ (.inl (.inr (.inl b)))))
          ((restrictWord A).val (blockReal hτ) φ) := by
        rw [restrictWord, ite_eq_left h]
        simp only [Expr.val, hi, hb, ev_polyNeg, neg_one_smul]
        rfl
      rw [h2, hi, hb]
      simp only [blockImage]
      rw [hyx, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
      rw [show killPairs (pairPar p₁ p₂) (prod (𝕜 := K) o.md (freeFields K p₁ p₂ τ (.inl (.inl (i, b)))) _) = 0 from
        killPairs_gen _ _ hm _, smul_zero, zero_sub, killPairs_prod_inr, ih2, map_neg, LinearMap.neg_apply]
    · -- the other letters
      have h2 : ∀ o' ∈ A, o'.ty ≠ 1 := by simpa [h] using h1
      obtain ⟨hk, hs⟩ := killPairs_prod_of_sub_mem (blockImage_sub_mem (Ψ := Ψ) (τ := τ) h hl hr) (ih1 h2) o.md
      refine ⟨fun _ => hk, ?_⟩
      rw [hs hm, ih2, restrictWord, ite_eq_right h]
      split_ifs with h3
      · rw [h3] at hl hr ⊢
        have h0 : blockField τ 2 (φ o.l) (φ o.r) = 0 := by simp [blockField]
        rw [h0, map_zero, LinearMap.zero_apply]
        exact (zero_smul K _).symm
      · rfl

private theorem restrictSum_sound (t : Term) : ∀ (lab ctx : List (ℕ × ℕ)) (φ : ℕ → Ix (I₁ ⊕ I₂)),
    Fits blockSort ctx φ → (lab.map Prod.fst).Nodup → (∀ z ∈ lab, 2 ≤ z.1 ∧ ∀ y ∈ ctx, y.1 ≠ z.1) →
    wordOK (lab.reverse ++ ctx) t.ops = true →
    restrict hτ e hp ((splitReal (Ψ := Ψ) e hp).tv φ { t with lab := lab }) =
      (restrictSum t lab).val (blockReal hτ) φ
  | [], ctx, φ, hφ, _, _, ho => by
    rw [Realization.tv_nil _ φ rfl]
    unfold Realization.tv0
    rw [map_smul, (restrictWord_sound hτ e hp hφ t.ops ho).2, mul_smul, mul_smul]
    rfl
  | (x, s) :: lab, ctx, φ, hφ, hn, hz, ho => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hx := hz _ List.mem_cons_self
    have hne : ∀ y ∈ lab, y.1 ≠ x := fun y hy e => hn.1 (List.mem_map.mpr ⟨y, hy, e⟩)
    refine (congrArg _ ((splitReal (Ψ := Ψ) e hp).tv_cons φ t.cf t.sg t.dl x s lab t.ops (by simpa using hne))).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine restrictSum_sound t lab ((x, s) :: ctx) _ (hφ.update hx.1 hx.2 (Finset.mem_filter.mp hi).2) hn.2
      (fun z hz' => ⟨(hz z (List.mem_cons_of_mem _ hz')).1, fun y hy => ?_⟩) (by simpa using ho)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (hne z hz').symm
    · exact (hz z (List.mem_cons_of_mem _ hz')).2 y hy

/-- The values of the labels in a formula without free labels. -/
def noLabels : ℕ → Ix (I₁ ⊕ I₂) := args .none .none .none .none

/-- **The test is correct**: if `restrictOK e e'` is true, then the restriction of the vector with the formula `e` is
the vector with the formula `e'`. -/
theorem restrict_val {f f' : Expr} (h : restrictOK f f' = true) :
    restrict hτ e hp (f.val (splitReal (Ψ := Ψ) e hp) noLabels) = f'.val (blockReal hτ) noLabels := by
  have h0 : Fits blockSort [] (noLabels (I₁ := I₁) (I₂ := I₂)) := ⟨rfl, rfl, by simp⟩
  unfold restrictOK at h
  split at h
  · rename_i L hL
    rw [Bool.and_eq_true, List.all_eq_true] at h
    have h2 := Expr.val_eq_zero (blockReal hτ) blockSig_wf h0 h.2
    rw [Expr.val_sub, sub_eq_zero] at h2
    rw [Expr.normal_sound _ splitSig_wf h0 hL, ← h2]
    have h1 := h.1
    clear h h2 hL
    induction L with
    | nil => exact (map_zero _).trans (zero_smul K _).symm
    | cons t L ih =>
      rw [Realization.tvs_cons, map_add, List.foldr_cons, Expr.val_add, ih fun u hu => h1 u (List.mem_cons_of_mem _ hu)]
      have ht := h1 t List.mem_cons_self
      rw [termOK, Bool.and_eq_true] at ht
      have hl := labOK_iff.mp ht.1
      exact congrArg (· + _) (restrictSum_sound hτ e hp t t.lab [] _ h0 hl.1 (fun z hz => ⟨hl.2 z hz, by simp⟩)
        (by simpa using ht.2))
  · exact absurd h (by simp)

end Rule

end W1Infinity.BRST.Restriction
