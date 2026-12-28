module

public import W1Infinity.Correlators.Family
public import W1Infinity.VertexAlgebra.Decoupling
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators after adding a boson

Let `a` be a current of invertible level `κ` in a vertex algebra, and let `U₀, U₁, …` be fields that commute with `a`.
If the functional `ε` in the correlators vanishes on the image of the creation modes of `a`, then the correlators of

`U'_s = U_s - q ∂U_{s-1} + (a U_{s-1})`, where `U_{-1} = 0`,

are obtained from those of the `U_s` by composition with the Miura operator of one boson,
`∑ ∏ κ/(xᵢ-xⱼ)² ∏ (-q ∂ₖ)` (`cor_addBoson`). This is one step of the Miura transformation.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct
open Ser

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] (ε : V →ₗ[R] R)

/-! ### Expansion of sums -/

/-- The correlator as a multilinear function of the fields. -/
def corMulti (n : ℕ) (v : V) : MultilinearMap (const R n) (fun _ : Fin n => V) (Ser R n) where
  toFun b := cor ε b v
  map_update_add' {inst} b i y z := by
    have e : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    exact cor_update_add ε b i y z v
  map_update_smul' {inst} b i r y := by
    have e : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    exact cor_update_smul ε b i r y v

/-- The correlator of sums of fields. -/
theorem cor_add {n : ℕ} (y z : Fin n → V) (v : V) : cor ε (fun i => z i + y i) v =
    ∑ χ : Fin n → Bool, cor ε (fun i => if χ i then z i else y i) v := by
  have h : cor ε (z + y) v = ∑ s : Finset (Fin n), cor ε (s.piecewise z y) v :=
    (corMulti ε n v).map_add_univ z y
  refine h.trans ?_
  refine Finset.sum_bij' (fun s _ => fun i => decide (i ∈ s))
    (fun χ _ => Finset.univ.filter fun i => χ i = true) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun s _ => ?_) (fun χ _ => ?_) fun s _ => ?_
  · ext i; simp
  · funext i; simp
  · refine congrArg (fun b => cor ε b v) (funext fun i => ?_)
    simp [Finset.piecewise]

/-! ### Factorization -/

section Factor

variable {ε} {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R))
  (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0)

theorem counit_creation (r : ℕ) (v : MultiHeisenbergVOA R 1 (κ : R)) :
    MultiHeisenbergVOA.counit (prod (𝕜 := R) (-1 - (r : ℤ)) (MultiHeisenbergVOA.J 0) v) = 0 := by
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.counit_apply, MultiHeisenbergVOA.aMode_neg_val,
    map_mul, MvPolynomial.aeval_X, Pi.zero_apply, zero_mul]

include hε in
/-- A functional that vanishes on the image of the creation modes of `a` factorizes on `H(κ) ⊗ Com(a)`. -/
theorem functional_decouplingHom (x : MultiHeisenbergVOA R 1 (κ : R))
    (c : (commutantOf R a).carrier) :
    ε (decouplingHom h (x ⊗ₜ c)) = MultiHeisenbergVOA.counit x * ε c.1 := by
  have hx : x ∈ allWords R (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) :=
    allWords_J (κ : R) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, zero_mul]
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add, add_mul]
  | smul r x _ hx =>
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    cases l with
    | nil =>
      rw [modeWord_nil, decouplingHom_vac_tmul, MultiHeisenbergVOA.vac_eq,
        MultiHeisenbergVOA.counit_vac, one_mul]
    | cons p l =>
      obtain ⟨i, r⟩ := p
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [modeWord_cons, counit_creation, zero_mul, ← prod_left, VertexAlgHom.map_prod]
      have e : decouplingHom h (MultiHeisenbergVOA.J (κ := (κ : R)) (0 : Fin 1) ⊗ₜ[R]
          vac (𝕜 := R)) = a := by
        rw [decouplingHom_tmul, heisenbergHom_J]; exact prod_neg_one_vac _
      rw [e, hε]

include h hε in
/-- **Factorization of correlators** of `a` and fields commuting with `a`, if `ε(a₍₋₁₋ᵣ₎v) = 0` for all `v`, `r ≥ 0`. -/
theorem cor_factor {n : ℕ} (χ : Fin n → Bool) (y : Fin n → V)
    (hy : ∀ i, y i ∈ (commutantOf R a).carrier) :
    cor ε (fun i => prod (𝕜 := R) (-1) (ins R a χ i) (y i)) (vac (𝕜 := R)) =
      haf (fun i j => const R n κ * invSq i j) χ * cor ε y (vac (𝕜 := R)) := by
  let y' : Fin n → (commutantOf R a).carrier := fun i => ⟨y i, hy i⟩
  let Φ := decouplingHom h
  -- the insertions as images of pure tensors
  have e1 : ∀ i, Φ (ins R (MultiHeisenbergVOA.J (κ := (κ : R)) 0) χ i ⊗ₜ y' i) =
      prod (𝕜 := R) (-1) (ins R a χ i) (y i) := fun i => by
    have e2 : heisenbergHom h (ins R (MultiHeisenbergVOA.J (κ := (κ : R)) 0) χ i) = ins R a χ i := by
      unfold ins
      split
      · exact heisenbergHom_J h 0
      · exact VertexAlgHom.map_vac _
    refine (decouplingHom_tmul h _ _).trans ?_
    rw [e2]
  have e3 : Φ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := R) := VertexAlgHom.map_vac Φ
  let ε' : (commutantOf R a).carrier →ₗ[R] R := ε ∘ₗ (commutantOf R a).carrier.subtype
  have h2 := cor_hom Φ (ε := ε ∘ₗ Φ.toLinearMap) (ε' := ε) (fun _ => rfl)
    (fun i => ins R (MultiHeisenbergVOA.J (κ := (κ : R)) 0) χ i ⊗ₜ y' i)
    (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R))
  rw [e3] at h2
  have h3 := cor_tensor (ε₁ := MultiHeisenbergVOA.counit) (ε₂ := ε') (ε := ε ∘ₗ Φ.toLinearMap)
    (functional_decouplingHom h hε) (ins R (MultiHeisenbergVOA.J (κ := (κ : R)) 0) χ) y'
    (vac (𝕜 := R)) (vac (𝕜 := R))
  have h4 := cor_current (boson_current (κ : R) (0 : Fin 1)) (ε := MultiHeisenbergVOA.counit)
    counit_creation (by rw [MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac]) χ
  have h5 : cor ε' y' (vac (𝕜 := R)) = cor ε y (vac (𝕜 := R)) :=
    (cor_hom (commutantOf R a).valHom (ε := ε') (ε' := ε) (fun _ => rfl) y' (vac (𝕜 := R))).symm
  rw [← h4, ← h5, ← h3, ← h2]
  exact congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun i => (e1 i).symm)

end Factor

/-! ### Families of fields -/

section Steps

theorem cor_eq_zero {n : ℕ} (b : Fin n → V) (i : Fin n) (hb : b i = 0) (v : V) : cor ε b v = 0 := by
  have h := cor_update_smul ε b i 0 0 v
  rw [smul_zero, map_zero, zero_mul, ← hb, Function.update_eq_self] at h
  exact h

omit [CommRing R] [Algebra ℚ R] [Module R V] [VertexAlgebra R V] in
/-- The sequence `0, f₀, f₁, …`. -/
def shiftSeq (f : ℕ → V) : ℕ → V
  | 0 => 0
  | s + 1 => f s

variable (R) in
/-- The sequence of fields at a point that is paired (`true`) or not (`false`). -/
def modSeq (q : R) (b : Bool) (f : ℕ → V) (s : ℕ) : V :=
  if b then shiftSeq f s else f s - q • T (𝕜 := R) (shiftSeq f s)

/-- The family of correlators of sequences of fields. -/
def corFam {n : ℕ} (f : Fin n → ℕ → V) (s : Fin n → ℕ) : Ser R n :=
  cor ε (fun i => f i (s i)) (vac (𝕜 := R))

theorem lowerAt_corFam {n : ℕ} (f : Fin n → ℕ → V) (i : Fin n) :
    lowerAt i (corFam ε f) = corFam ε (Function.update f i (shiftSeq (f i))) := by
  funext s
  rw [lowerAt_apply]
  unfold corFam
  split
  · rename_i h
    refine (cor_eq_zero ε _ i ?_ _).symm
    rw [Function.update_self, h]; rfl
  · rename_i h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    refine congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, hk]; rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]

theorem stepAt_corFam {n : ℕ} (q : R) (χ : Fin n → Bool) (f : Fin n → ℕ → V) (i : Fin n) :
    stepAt D (const R n q) χ i (corFam ε f) =
      corFam ε (Function.update f i (modSeq R q (χ i) (f i))) := by
  unfold stepAt
  cases h : χ i with
  | true =>
    rw [ite_eq_left rfl, lowerAt_corFam]
    rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    funext s
    rw [derivAt_apply, lowerAt_corFam]
    unfold corFam
    -- expand the field at the point `i`
    have e : ∀ g : ℕ → V, (fun j => Function.update f i g j (s j)) =
        Function.update (fun j => f j (s j)) i (g (s i)) := fun g => by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have e1 : modSeq R q false (f i) (s i) =
        f i (s i) + (-q) • T (𝕜 := R) (shiftSeq (f i) (s i)) := by
      unfold modSeq; rw [ite_eq_right Bool.false_ne_true]; module
    rw [e, e, e1, cor_update_add, cor_update_smul, cor_T, map_neg]
    have e2 : Function.update (fun j => f j (s j)) i (f i (s i)) = fun j => f j (s j) :=
      Function.update_eq_self i _
    rw [e2]
    ring

theorem steps_corFam {n : ℕ} (q : R) (χ : Fin n → Bool) (U : ℕ → V) : ∀ l : List (Fin n), l.Nodup →
    steps D (const R n q) χ l (corFam ε fun _ => U) =
      corFam ε (fun i => if i ∈ l then modSeq R q (χ i) U else U)
  | [], _ => by
    refine congrArg (corFam ε) (funext fun i => ?_)
    rw [ite_eq_right List.not_mem_nil]
  | i :: l, hl => by
    have hi := (List.nodup_cons.mp hl).1
    rw [steps_cons, steps_corFam q χ U l (List.nodup_cons.mp hl).2, stepAt_corFam]
    refine congrArg (corFam ε) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ite_eq_right hi, ite_eq_left List.mem_cons_self]
    · rw [Function.update_of_ne hj]
      by_cases hjl : j ∈ l
      · rw [ite_eq_left hjl, ite_eq_left (List.mem_cons_of_mem _ hjl)]
      · rw [ite_eq_right hjl, ite_eq_right fun h => (List.mem_cons.mp h).elim hj hjl]

variable {ε} in
/-- **Adding a boson.** If `ε` vanishes on the image of the creation modes of `a` and the `U_s` commute with `a`, the
correlators of `(a U_{s-1}) + U_s - q ∂U_{s-1}` are those of `U_s` composed with the Miura operator of one boson. -/
theorem cor_addBoson {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R))
    (hε : ∀ (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0) {U : ℕ → V}
    (hU : ∀ s, U s ∈ (commutantOf R a).carrier) {p : R} (hp : (κ : R) = -p) (q : R) {n : ℕ}
    (s : Fin n → ℕ) :
    corFam ε (fun _ s => prod (𝕜 := R) (-1) a (shiftSeq U s) + (U s - q • T (𝕜 := R) (shiftSeq U s))) s =
      wickOp D invSq (const R n p) (const R n q) (corFam ε fun _ => U) s := by
  have hshift : ∀ s, shiftSeq U s ∈ (commutantOf R a).carrier := fun s => by
    cases s with
    | zero => exact zero_mem _
    | succ s => exact hU s
  have hmod : ∀ (b : Bool) (s : ℕ), modSeq R q b U s ∈ (commutantOf R a).carrier := fun b s => by
    unfold modSeq
    split
    · exact hshift s
    · exact sub_mem (hU s) (Submodule.smul_mem _ _ ((commutantOf R a).T_mem' (hshift s)))
  rw [wickOp_apply]
  refine (cor_add ε (fun i => U (s i) - q • T (𝕜 := R) (shiftSeq U (s i)))
    (fun i => prod (𝕜 := R) (-1) a (shiftSeq U (s i))) _).trans ?_
  refine Finset.sum_congr rfl fun χ _ => ?_
  have e1 : (fun i => if χ i then prod (𝕜 := R) (-1) a (shiftSeq U (s i)) else
      U (s i) - q • T (𝕜 := R) (shiftSeq U (s i))) =
      fun i => prod (𝕜 := R) (-1) (ins R a χ i) (modSeq R q (χ i) U (s i)) := by
    funext i
    unfold ins modSeq
    split
    · rfl
    · rw [vac_neg_one]
  rw [e1, cor_factor h hε χ _ fun i => hmod (χ i) (s i), steps_corFam ε q χ U _ (List.nodup_finRange n)]
  have e2 : (fun i j => const R n κ * (invSq i j : Ser R n)) =
      fun i j => -const R n p * invSq i j := by rw [hp, map_neg]
  rw [e2]
  congr 1
  unfold corFam
  refine congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun i => ?_)
  change _ = (if i ∈ List.finRange n then modSeq R q (χ i) U else U) (s i)
  rw [ite_eq_left (List.mem_finRange i)]

end Steps

end W1Infinity
