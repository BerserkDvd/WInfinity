module

public import W1Infinity.Boxes.LegChains
public import W1Infinity.Boxes.SlicesRecursion
public import W1Infinity.BRST.Hook.Basic
public import W1Infinity.BRST.LineOperators.Count.LineBranching

import Mathlib.Algebra.CharP.Algebra

/-!
# Counting equivariant maps by chains of horizontal strips

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of
contravariant type `m`. Let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `0 ≤ k < n`, of the
weight `k + i`, `x_a₍₋ᵢ₎` of the weight `i`, and `y_a₍₋ᵢ₎` of the weight `n - 1 + i` (`LineFree`). The basis vector `j`
of `ρ` has the weight `∑_i (n - 1 - i)(-wt_j(i))`, where the sum runs over the `n` rows of `𝔤𝔩(M+n|L)` that do not
belong to `𝔤𝔩(M|L)`. For the line spaces the leading parts of the homomorphisms of the line weight `w` are elements of
the space `lineInv` of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. This space has a finite dimension
(`finite_lineInv`). This file contains the upper bound for the dimension.

* `finrank_lineInv_le_card_finiteChain`: **the dimension is at most the number of the finite chains of horizontal
  strips**

      l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

  of the weight `∑_i (i + 1) |r_i/r_{i+1}| + ∑_i i |s_i/s_{i+1}| = w` such that the cell in the row `M` and the column
  `L` does not belong to `s_n`. Here `D ≥ w`, `E > w` and `E ≥ n`.
* `finrank_lineInv_le_card_avoidStates`: **the dimension is at most the number of the plane partitions with the
  asymptotic Young diagrams `Λ = (∅, l, mᵗ)` that do not contain the box `(L, M, M + n)`** and that have `w - w_Λ` boxes
  outside of the legs. Here `w_Λ` is the regularized number of the boxes of the legs (`legsSize`), and `w` is an
  integer. In particular there are no equivariant maps of a weight `w < w_Λ`.
* `finrank_lineInv_zero_le_card_finiteChain`, `finrank_lineInv_zero_le_card_avoidStates`: the same statements for
  `n = 0`, where `ρ` is a representation of `𝔤𝔩(M|L)`, and the box is `(L, M, M)`.
* The theorems with the ending `_of_bijective` are the statements for an arbitrary index set of `𝔤𝔩(M+n|L)`, which
  consists of `n` even indices `z i` and of the images `ι a` of the indices of `𝔤𝔩(M|L)`.

*Proof.* For the weight `w` only the letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎` with `i ≤ w` and `y_a₍₋ᵢ₎` with `n - 1 + i ≤ w` occur
(`finrank_lineInv_le_lineMaps`). The letters are removed one mode after the other, and every step replaces one of the
representations by a sum of representations of different types.

1. The letters `x_a₍₋D₎`, `t_k₍₋D₎` span the dual of the defining representation of `𝔤𝔩(M+n|L)`. By the Pieri rule they
   are absorbed by `ρ`, whose diagram `l` is replaced by the diagrams `r_{D-1}` with a horizontal strip `r_{D-1}/l`
   (`exists_rowStep`). The weight of this step is `D` for every box of the strip. The process continues with the modes
   `-(D - 1), …, -1`, and it ends with a representation of the type `r_0`.
2. In the same way the letters `y_a₍₋ᵢ₎` are absorbed by `σ`, beginning with the largest `i` (`exists_colStep`). The
   diagram `m` is replaced by diagrams `s_{E-1}, …, s_n`. The weight of the step from `s_{c+1}` to `s_c` is `c` for
   every box of `s_c/s_{c+1}`.
3. Now there are no letters. The representation of `𝔤𝔩(M+n|L)` of the type `s_0 = r_0` is restricted to `𝔤𝔩(M|L)`, and
   one row of the block is removed after the other. By the branching rule this gives the diagrams `s_1, …, s_n`, and the
   weight of the step from `s_c` to `s_{c+1}` is `c` for every box of `s_c/s_{c+1}` (`exists_branchStep`).
4. By Schur's lemma the two representations of `𝔤𝔩(M|L)` that remain have the same diagram `s_n`, and this diagram does
   not contain the cell `(M, L)`.

The numbers of the chains satisfy the corresponding inequalities (`W1Infinity.Boxes.SlicesRecursion`), so the three
processes are three inductions. The second statement follows from the first one and from `card_finiteChain_le`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

universe u

/-! ### Numbers of chains -/

section Chains

variable {l m : YoungDiagram} {c : ℕ × ℕ} {D E n : ℕ} {w : ℤ}

/-- The number of the finite chains from `l` to `m` of the weight `w` such that the cell `c` does not belong to the
diagram number `n` on the left side. Here `w` is an integer. -/
private def chainCard (l m : YoungDiagram) (c : ℕ × ℕ) (D E n : ℕ) (w : ℤ) : ℕ :=
  Nat.card {F : FiniteChain l m D E // (F.weight : ℤ) = w ∧ ∀ i : Fin (E + 1), (i : ℕ) = n → c ∉ F.left i}

/-- The condition on the cell, for the diagram number `n`. -/
private theorem forall_left_iff (F : FiniteChain l m D E) (hE : n ≤ E) :
    (∀ i : Fin (E + 1), (i : ℕ) = n → c ∉ F.left i) ↔ c ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩ :=
  ⟨fun h => h _ rfl, fun h i hi => by obtain rfl : i = ⟨n, Nat.lt_succ_of_le hE⟩ := Fin.ext hi; exact h⟩

/-- The number of the chains of a weight that is given by a natural number. -/
private theorem chainCard_eq (hE : n ≤ E) (w a : ℕ) : chainCard l m c D E n ((w : ℤ) - a) =
    Nat.card {F : FiniteChain l m D E // F.weight + a = w ∧ c ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun F => and_congr (by omega) (forall_left_iff F hE))

/-- There are no chains of negative weight. -/
private theorem chainCard_neg (hw : w < 0) : chainCard l m c D E n w = 0 := by
  have : IsEmpty {F : FiniteChain l m D E // (F.weight : ℤ) = w ∧ ∀ i : Fin (E + 1), (i : ℕ) = n → c ∉ F.left i} :=
    ⟨fun F => by have := F.2.1; omega⟩
  exact Nat.card_of_isEmpty

variable {κ : Type*} [Fintype κ] {t : κ → YoungDiagram} (ht : Function.Injective t)
include ht

/-- **One more step on the right side** in the number of the chains. -/
private theorem sum_chainCard_right_le (hs : ∀ k, IsHorizontalStrip l (t k)) (hE : n ≤ E) :
    ∑ k, chainCard (t k) m c D E n (w - ((D + 1) * ((t k).card - l.card) : ℕ)) ≤ chainCard l m c (D + 1) E n w := by
  classical
  obtain hw | hw := lt_or_ge w 0
  · refine (Finset.sum_eq_zero fun k _ => chainCard_neg ?_).trans_le (Nat.zero_le _)
    omega
  · obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    have h1 := FiniteChain.sum_card_snocRight_le (m := m) (L := c.2) (M := c.1) (D := D) (w := w)
      (A := Finset.univ.image t) (l := l) (fun ν hν => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hν
        exact hs k) hE
    rw [Finset.sum_image fun _ _ _ _ h => ht h] at h1
    have h2 := chainCard_eq (l := l) (m := m) (c := c) (D := D + 1) hE w 0
    rw [Nat.cast_zero, sub_zero] at h2
    rw [Finset.sum_congr rfl fun k _ => chainCard_eq hE w _, h2]
    exact h1

/-- **One more step on the left side** in the number of the chains. -/
private theorem sum_chainCard_left_le (hs : ∀ k, IsHorizontalStrip m (t k)) (hE : n ≤ E) :
    ∑ k, chainCard l (t k) c D E n (w - (E * ((t k).card - m.card) : ℕ)) ≤ chainCard l m c D (E + 1) n w := by
  classical
  obtain hw | hw := lt_or_ge w 0
  · refine (Finset.sum_eq_zero fun k _ => chainCard_neg ?_).trans_le (Nat.zero_le _)
    omega
  · obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    have h1 := FiniteChain.sum_card_snocLeft_le (l := l) (L := c.2) (M := c.1) (D := D) (w := w)
      (A := Finset.univ.image t) (m := m) (fun ν hν => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hν
        exact hs k) hE
    rw [Finset.sum_image fun _ _ _ _ h => ht h] at h1
    have h2 := chainCard_eq (l := l) (m := m) (c := c) (D := D) (Nat.le_succ_of_le hE) w 0
    rw [Nat.cast_zero, sub_zero] at h2
    rw [Finset.sum_congr rfl fun k _ => chainCard_eq hE w _, h2]
    exact h1

/-- **One more step at the beginning** in the number of the chains without steps on the right side. -/
private theorem sum_chainCard_first_le (hs : ∀ k, IsHorizontalStrip (t k) l) (hE : n ≤ E) :
    ∑ k, chainCard (t k) m c 0 E n (w - ((t k).card - m.card)) ≤ chainCard l m c 0 (E + 1) (n + 1) w := by
  classical
  -- there are chains only for `m ⊆ ν`
  have h0 : ∀ {ν : YoungDiagram} (F : FiniteChain ν m 0 E), m.card ≤ ν.card := fun {ν} F => by
    have h1 : F.left 0 = ν := F.zero.symm.trans F.right_last
    have h2 : ∀ i : Fin (E + 1), (F.left i).card ≤ (F.left 0).card := fun i => by
      induction i using Fin.induction with
      | zero => exact le_rfl
      | succ i ih => exact (F.strip_left i).card_le.trans ih
    exact (congrArg YoungDiagram.card F.left_last).symm.le.trans ((h2 _).trans (congrArg YoungDiagram.card h1).le)
  obtain hw | hw := lt_or_ge w 0
  · refine (Finset.sum_eq_zero fun k _ => ?_).trans_le (Nat.zero_le _)
    have : IsEmpty {F : FiniteChain (t k) m 0 E // (F.weight : ℤ) = w - ((t k).card - m.card) ∧
        ∀ i : Fin (E + 1), (i : ℕ) = n → c ∉ F.left i} := ⟨fun F => by
      have h1 := F.2.1
      have h2 := h0 F.1
      omega⟩
    exact Nat.card_of_isEmpty
  · obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    have h1 := FiniteChain.sum_card_consLeft_le (m := m) (L := c.2) (M := c.1) (w := w)
      (A := Finset.univ.image t) (l := l) (fun ν hν => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hν
        exact hs k) hE
    rw [Finset.sum_image fun _ _ _ _ h => ht h] at h1
    have h2 := chainCard_eq (l := l) (m := m) (c := c) (D := 0) (Nat.succ_le_succ hE) w 0
    rw [Nat.cast_zero, sub_zero] at h2
    have h3 : ∀ k, chainCard (t k) m c 0 E n ((w : ℤ) - ((t k).card - m.card)) =
        Nat.card {F : FiniteChain (t k) m 0 E //
          F.weight + ((t k).card - m.card) = w ∧ c ∉ F.left ⟨n, Nat.lt_succ_of_le hE⟩} := fun k =>
      Nat.card_congr (Equiv.subtypeEquivRight fun F => and_congr (by have := h0 F; omega) (forall_left_iff F hE))
    rw [Finset.sum_congr rfl fun k _ => h3 k, h2]
    exact h1

end Chains

/-! ### The three inductions -/

section Induction

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} {R : Type u}
  [DecidableEq R] [Fintype R] {q : R → Parity} {J' : Type*} {m : YoungDiagram}

/-- **The bound without letters**: the equivariant maps from `σ` to the restriction of `ρ`, by induction on `n`. -/
private theorem finrank_branchMaps_le {z : Fin n → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    (hz : ∀ i, q (z i) = .even) {d : ℕ} {ρ : GlRep K q (Fin d)} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {σ : GlRep K (q ∘ ι) J'} (hσ : σ.IsContravariant m) (w : ℤ) : Module.finrank K (branchMaps z ι ρ σ w) ≤
      chainCard l m (evenCount (q ∘ ι), oddCount (q ∘ ι)) 0 n n w := by
  have : CharZero K := algebraRat.charZero K
  induction n generalizing R d l w with
  | zero =>
    obtain ⟨h1, h2⟩ := finrank_branchMaps_zero h hρ hσ w
    by_cases h3 : Module.finrank K (branchMaps z ι ρ σ w) = 0
    · rw [h3]
      exact Nat.zero_le _
    · obtain ⟨rfl, rfl⟩ := h2 h3
      have h4 := FiniteChain.card_const (L := oddCount (q ∘ ι)) (M := evenCount (q ∘ ι)) hσ.inHook
      have h5 := chainCard_eq (l := l) (m := l) (c := (evenCount (q ∘ ι), oddCount (q ∘ ι))) (D := 0)
        (E := 0) (n := 0) le_rfl 0 0
      rw [Nat.cast_zero, sub_zero] at h5
      rw [h5]
      exact h1.trans h4.ge
  | succ n ih =>
    obtain ⟨z', ι', hι', hz', h', T, d', X, hT, hX, hle⟩ := exists_branchStep h hz hρ hσ w
    obtain rfl : ι = Subtype.val ∘ ι' := funext fun a => (hι' a).symm
    refine hle.trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (sum_chainCard_first_le (t := fun k : T => (k : YoungDiagram)) Subtype.val_injective (fun k => hT k k.2) le_rfl))
    exact ih (q := q ∘ Subtype.val) h' (fun i => (congrArg q (hz' i)).trans (hz _)) (hX k) hσ _

/-- **The bound without the letters `x_a`, `t_k`**, by induction on the number of the modes of the letters `y_a`. -/
private theorem finrank_lineMaps_zero_le {z : Fin n → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    (hz : ∀ i, q (z i) = .even) {d : ℕ} {ρ : GlRep K q (Fin d)} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {d' : ℕ} {σ : GlRep K (q ∘ ι) (Fin d')} (hσ : σ.IsContravariant m) (w : ℤ) (E : ℕ) :
    Module.finrank K (lineMaps n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w 0 E) ≤
      chainCard l m (evenCount (q ∘ ι), oddCount (q ∘ ι)) 0 (n + E) n w := by
  have : CharZero K := algebraRat.charZero K
  induction E generalizing d' m w with
  | zero =>
    obtain ⟨G, hG⟩ := exists_lineMaps_zero_injective (n := n) (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w
    refine ((finrank_le_sum (κ := Unit) (W' := fun _ => branchMaps z ι ρ σ w) (fun _ => G) (fun _ f hf => (hG f hf).1)
      fun f hf h0 => (hG f hf).2 (h0 ())).trans ?_).trans (finrank_branchMaps_le h hz hρ hσ w)
    simp
  | succ E ih =>
    obtain ⟨κ, _, t, d'', Y, ht, hs, hY, hle⟩ := exists_colStep (n := n) (ρ.restrict (injective_of_elim h))
      (rowWeight z ρ) hσ w 0 E
    exact hle.trans ((Finset.sum_le_sum fun i _ => ih (hY i) _).trans
      (sum_chainCard_left_le ht hs (Nat.le_add_right n E)))

/-- **The bound for all letters**, by induction on the number of the modes of the letters `x_a`, `t_k`. -/
private theorem finrank_lineMaps_le {z : Fin n → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    (hz : ∀ i, q (z i) = .even) {d : ℕ} {ρ : GlRep K q (Fin d)} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {d' : ℕ} {σ : GlRep K (q ∘ ι) (Fin d')} (hσ : σ.IsContravariant m) (w : ℤ) (D E : ℕ) :
    Module.finrank K (lineMaps n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w D E) ≤
      chainCard l m (evenCount (q ∘ ι), oddCount (q ∘ ι)) D (n + E) n w := by
  induction D generalizing d l w with
  | zero => exact finrank_lineMaps_zero_le h hz hρ hσ w E
  | succ D ih =>
    obtain ⟨κ, _, t, d'', X, ht, hs, hX, hle⟩ := exists_rowStep h hz hρ σ w D E
    exact hle.trans ((Finset.sum_le_sum fun k _ => ih (hX k) _).trans
      (sum_chainCard_right_le ht hs (Nat.le_add_right n E)))

end Induction

/-! ### Representations with arbitrary bases -/

section Bases

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} {R : Type u}
  [DecidableEq R] [Fintype R] {q : R → Parity} {J J' : Type*} {l m : YoungDiagram}

/-- **The bound for representations with arbitrary bases.** -/
private theorem finrank_lineMaps_le' {z : Fin n → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    (hz : ∀ i, q (z i) = .even) {ρ : GlRep K q J} (hρ : ρ.IsContravariant l) {σ : GlRep K (q ∘ ι) J'}
    (hσ : σ.IsContravariant m) (w : ℤ) (D E : ℕ) :
    Module.finrank K (lineMaps n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w D E) ≤
      chainCard l m (evenCount (q ∘ ι), oddCount (q ∘ ι)) D (n + E) n w := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨d, ρ', g, hg, hρ'⟩ := hρ.exists_fin_basis
  obtain ⟨d', σ', g', hg', hσ'⟩ := hσ.exists_fin_basis
  refine le_trans ?_ (finrank_lineMaps_le h hz hρ' hσ' w D E)
  let Λ : (J →₀ K) ⊗[K] LineFree K n (q ∘ ι) →ₗ[K] (Fin d →₀ K) ⊗[K] LineFree K n (q ∘ ι) :=
    TensorProduct.map g.symm.toLinearMap LinearMap.id
  have hΛ : ∀ z, TensorProduct.map g.toLinearMap LinearMap.id (Λ z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u f => simp [Λ]
  have h1 : (ρ.restrict (injective_of_elim h)).IsHom (ρ'.restrict (injective_of_elim h)) g.symm.toLinearMap :=
    ⟨fun x => hg.symm.map_op (ι x.1, ι x.2), hg.symm.map_sign⟩
  refine (finrank_le_sum (κ := Unit) (W := lineMaps n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w D E)
    (W' := fun _ => lineMaps n (ρ'.restrict (injective_of_elim h)) (rowWeight z ρ') σ' w D E)
    (fun _ => LinearMap.lcomp K _ g'.toLinearMap ∘ₗ LinearMap.compRight K Λ) (fun _ f hf => ?_) fun f _ h0 => ?_).trans
      (by simp)
  · refine comp_mem_weightMaps' (T := (Fin d →₀ K) ⊗[K] LineFree K n (q ∘ ι)) (σ := σ) (f := Λ ∘ₗ f) hg'.map_op ?_
    have h2 := comp_mem_weightMaps (g := Λ) (c := 0) (O' := lineOp n (ρ'.restrict (injective_of_elim h)))
      (E' := lineEnergy n (q ∘ ι) (rowWeight z ρ')) (P' := tensorIn _ (letterSpan (commOPE K (linePar n (q ∘ ι)))
        (lineModes I n D E))) (fun x t _ => map_lineOp h1 x t) (fun t _ => map_lineEnergy (fun u => ?_) t)
        (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) hf
    · rwa [sub_zero] at h2
    · rw [Int.cast_zero, zero_smul, add_zero]
      exact map_wtOp_rowWeight z hg.symm.map_op u
  · refine LinearMap.ext fun u => ?_
    have h2 : Λ (f (g' (g'.symm u))) = 0 := LinearMap.congr_fun (h0 ()) (g'.symm u)
    rw [g'.apply_symm_apply] at h2
    rw [← hΛ (f u), h2, map_zero]
    rfl

end Bases

/-! ### The main theorems -/

section Main

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} {J J' : Type*}
  {l m : YoungDiagram}

section General

variable {R : Type u} [DecidableEq R] [Fintype R] {q : R → Parity} {z : Fin n → R} {ι : I → R}
  (h : Function.Bijective (Sum.elim z ι)) (hz : ∀ i, q (z i) = .even) {ρ : GlRep K q J} (hρ : ρ.IsContravariant l)
  {σ : GlRep K (q ∘ ι) J'} (hσ : σ.IsContravariant m)
include hρ

/-- The weights of the basis vectors of a representation of contravariant type are not negative. -/
private theorem rowWeight_nonneg (z : Fin n → R) (j : J) : 0 ≤ rowWeight z ρ j := by
  have : CharZero K := algebraRat.charZero K
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ((isContravariant_iff.mp hρ).wt_nonneg j (z i))
  have := i.2
  omega

include hz hσ

/-- **The upper bound by chains, for arbitrary index sets.** Let the index set `R` of `𝔤𝔩(M+n|L)` consist of `n` even
indices `z i` and of the images `ι a` of the indices of `𝔤𝔩(M|L)`. Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`, where the basis vector `j` has the weight `∑_i (n - 1 - i)(-wt_j(z i))`, and `σ` a
representation of `𝔤𝔩(M|L)` of contravariant type `m`. For all `D ≥ w`, `E > w`, `E ≥ n` the dimension of the space of
the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F` is at most the number of the finite chains of horizontal
strips

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of the weight `w` such that the cell in the row `M` and the column `L` does not belong to `s_n`. -/
theorem finrank_lineInv_le_card_finiteChain_of_bijective {w D E : ℕ} (hD : w ≤ D) (hE : w < E) (hn : n ≤ E) :
    Module.finrank K (lineInv n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w) ≤
      Nat.card {F : FiniteChain l m D E // F.weight = w ∧
        (evenCount (q ∘ ι), oddCount (q ∘ ι)) ∉ F.left ⟨n, Nat.lt_succ_of_le hn⟩} := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hσ.finite
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (finrank_lineInv_le_lineMaps (rowWeight_nonneg hρ z) (w := w) (D := D) (E := E) (by omega) (by omega)).trans
    ((finrank_lineMaps_le' h hz hρ hσ w D E).trans ?_)
  have h1 := chainCard_eq (l := l) (m := m) (c := (evenCount (q ∘ ι), oddCount (q ∘ ι))) (D := D) hn w 0
  rw [Nat.cast_zero, sub_zero] at h1
  exact h1.le

/-- **The upper bound by plane partitions, for arbitrary index sets.** In the situation of the preceding theorem the
dimension of the space of the equivariant maps of the weight `w` is at most the number of the plane partitions `T` with
the asymptotic Young diagrams `Λ = (∅, l, mᵗ)` that do not contain the box `(L, M, M + n)` and for which the number of
the boxes outside of the legs is `w - w_Λ`. Here `w_Λ` is the regularized number of the boxes of the legs. -/
theorem finrank_lineInv_le_card_avoidStates_of_bijective (w : ℤ) :
    Module.finrank K (lineInv n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w) ≤
      Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose])
        ![oddCount (q ∘ ι), evenCount (q ∘ ι), evenCount (q ∘ ι) + n] //
          (T.1.size : ℤ) + legsSize ![⊥, l, m.transpose] = w} := by
  obtain hw | hw := lt_or_ge w 0
  · rw [lineInv_eq_bot (rowWeight_nonneg hρ z) hw, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  have h1 := finrank_lineInv_le_card_finiteChain_of_bijective h hz hρ hσ (w := w) (D := w) (E := n + (w + 1)) le_rfl
    (by omega) (Nat.le_add_right _ _)
  refine h1.trans ?_
  obtain hd | hd := lt_or_ge w (legsChain l m).weight
  · -- there are no chains of a weight smaller than the weight of the chain of the legs
    have : IsEmpty {F : FiniteChain l m w (n + (w + 1)) // F.weight = w ∧
        (evenCount (q ∘ ι), oddCount (q ∘ ι)) ∉ F.left ⟨n, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩} :=
      ⟨fun F => by
        have h2 := F.1.weight_legsChain_le
        have h3 := F.2.1
        omega⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
    refine (card_finiteChain_le (d := d) (Nat.le_add_right n _)).trans (Nat.card_congr (Equiv.subtypeEquivRight
      fun T => ?_)).le
    rw [legsSize_eq_weight]
    push_cast
    omega

end General

/-! #### The case `N = M + n` -/

section Hook

variable {p : I → Parity} {ρ : GlRep K (Hook.rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'}
  (hσ : σ.IsContravariant m) {k : J → ℤ} (hk : ∀ j, k j = ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * -ρ.wt j (.inl i))
include hρ hσ hk

/-- **The upper bound by chains of horizontal strips, `N = M + n`.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`. The rows of `𝔤𝔩(M+n|L)`
are the rows `i = 0, …, n - 1` of the block and the rows of `𝔤𝔩(M|L)`, and the basis vector `j` of `ρ` has the weight
`k j = ∑_i (n - 1 - i)(-wt_j(i))`. Let `D ≥ w`, `E > w` and `E ≥ n`. The dimension of the space of the equivariant maps
of the weight `w` from `σ` to `ρ ⊗ F`, where `F` is the algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, is at
most the number of the finite chains of horizontal strips

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of the weight `∑_i (i + 1) |r_i/r_{i+1}| + ∑_i i |s_i/s_{i+1}| = w` such that the cell in the row `M` and the column `L`
does not belong to `s_n`. -/
theorem finrank_lineInv_le_card_finiteChain {w D E : ℕ} (hD : w ≤ D) (hE : w < E) (hn : n ≤ E) :
    Module.finrank K (lineInv n (p := p) (ρ.restrict Sum.inr_injective) k σ w) ≤ Nat.card {F : FiniteChain l m D E //
      F.weight = w ∧ (evenCount p, oddCount p) ∉ F.left ⟨n, Nat.lt_succ_of_le hn⟩} := by
  obtain rfl : k = rowWeight Sum.inl ρ := funext hk
  exact finrank_lineInv_le_card_finiteChain_of_bijective (z := Sum.inl) (ι := Sum.inr)
    (by rw [Sum.elim_inl_inr]; exact Function.bijective_id) (fun _ => rfl) hρ hσ hD hE hn

/-- **The upper bound by plane partitions, `N = M + n`.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant
type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`. The dimension of the space of the
equivariant maps of the weight `w` from `σ` to `ρ ⊗ F` is at most the number of the plane partitions `T` with the
asymptotic Young diagrams `Λ = (∅, l, mᵗ)` that do not contain the box `(L, M, M + n)` and that have `w - w_Λ` boxes
outside of the legs. Here `w_Λ` is the regularized number of the boxes of the legs, and `w` is an integer. -/
theorem finrank_lineInv_le_card_avoidStates (w : ℤ) :
    Module.finrank K (lineInv n (p := p) (ρ.restrict Sum.inr_injective) k σ w) ≤
      Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) ![oddCount p, evenCount p, evenCount p + n] //
        (T.1.size : ℤ) + legsSize ![⊥, l, m.transpose] = w} := by
  obtain rfl : k = rowWeight Sum.inl ρ := funext hk
  exact finrank_lineInv_le_card_avoidStates_of_bijective (z := Sum.inl) (ι := Sum.inr)
    (by rw [Sum.elim_inl_inr]; exact Function.bijective_id) (fun _ => rfl) hρ hσ w

end Hook

/-! #### The case `N = M` -/

section Matter

variable {p : I → Parity} {ρ : GlRep K p J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m)
include hρ hσ

omit [DecidableEq I] [Fintype I] hρ hσ in
/-- For `n = 0` there are only the indices of `𝔤𝔩(M|L)`. -/
private theorem bijective_elim_id : Function.Bijective (Sum.elim (Fin.elim0 : Fin 0 → I) id) :=
  ⟨by rintro (i | a) (i' | a') h; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ h], fun a => ⟨.inr a, rfl⟩⟩

omit [Fintype I] [Algebra ℚ K] hρ hσ in
/-- For `n = 0` all basis vectors have the weight zero. -/
private theorem rowWeight_elim0 (ρ : GlRep K p J) : rowWeight (Fin.elim0 : Fin 0 → I) ρ = fun _ => 0 :=
  funext fun j => by simp [rowWeight]

/-- **The upper bound by chains of horizontal strips, `N = M`.** Let `ρ` and `σ` be representations of `𝔤𝔩(M|L)` of
contravariant types `l` and `m`, and let `D ≥ w` and `E > w`. The dimension of the space of the equivariant maps of the
weight `w` from `σ` to `ρ ⊗ F`, where `F` is the algebra of the letters `x_a₍₋ᵢ₎` of the weight `i` and `y_a₍₋ᵢ₎` of the
weight `i - 1`, is at most the number of the finite chains of horizontal strips

    l = r_D ⊆ ⋯ ⊆ r_1 ⊆ r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of the weight `∑_i (i + 1) |r_i/r_{i+1}| + ∑_i i |s_i/s_{i+1}| = w` such that the cell in the row `M` and the column `L`
does not belong to `s_0`. -/
theorem finrank_lineInv_zero_le_card_finiteChain {w D E : ℕ} (hD : w ≤ D) (hE : w < E) :
    Module.finrank K (lineInv 0 ρ (fun _ => 0) σ w) ≤ Nat.card {F : FiniteChain l m D E //
      F.weight = w ∧ (evenCount p, oddCount p) ∉ F.left 0} := by
  rw [← rowWeight_elim0 ρ]
  exact finrank_lineInv_le_card_finiteChain_of_bijective (z := Fin.elim0) (ι := id) bijective_elim_id
    (fun i => i.elim0) hρ hσ hD hE (Nat.zero_le E)

/-- **The upper bound by plane partitions, `N = M`.** Let `ρ` and `σ` be representations of `𝔤𝔩(M|L)` of contravariant
types `l` and `m`. The dimension of the space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F` is at most
the number of the plane partitions `T` with the asymptotic Young diagrams `Λ = (∅, l, mᵗ)` that do not contain the box
`(L, M, M)` and that have `w - w_Λ` boxes outside of the legs. Here `w_Λ` is the regularized number of the boxes of the
legs, and `w` is an integer. -/
theorem finrank_lineInv_zero_le_card_avoidStates (w : ℤ) : Module.finrank K (lineInv 0 ρ (fun _ => 0) σ w) ≤
    Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) (cosetBox p) //
      (T.1.size : ℤ) + legsSize ![⊥, l, m.transpose] = w} := by
  rw [← rowWeight_elim0 ρ]
  exact finrank_lineInv_le_card_avoidStates_of_bijective (z := Fin.elim0) (ι := id) bijective_elim_id
    (fun i => i.elim0) hρ hσ w

end Matter

end Main

end W1Infinity.BRST
