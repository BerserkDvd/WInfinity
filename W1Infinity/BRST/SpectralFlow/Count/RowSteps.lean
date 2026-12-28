module

public import W1Infinity.BRST.Hook.Basic
public import W1Infinity.BRST.Representations.GlContravariant
public import W1Infinity.BRST.SpectralFlow.Count.DimensionBounds

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# Steps for the letters `x_a`, `t_s` and for the rows of the block

The rows of `𝔤𝔩(M+n|L)` are the `n` rows of the block and the rows of `𝔤𝔩(M|L)`, which are the elements of the set `I`.
Let `S` be a set of rows that contains `I`. We consider representations `X` of `𝔤𝔩(S)` of contravariant types, and the
equivariant maps from a representation `σ` of `𝔤𝔩(M|L)` to `X ⊗ F`, where `F` consists of polynomials in the letters
`t_s₍ₘ₎`, `x_a₍ₘ₎`, `y_a₍ₘ₎`. Let `Γ(r)` be integers for the rows. The basis vector `j` of `X` has the weight
`∑_{r ∈ S} Γ(r) wt_j(r)` (`gapWeight`). The field has characteristic zero.

* `setPar p S`, `setInner hS X`: the parities of the rows in `S`, and the restriction of `X` to `𝔤𝔩(M|L)`.
* `exists_isSeparation_rows`: the block of the letters `x_a`, `a ∈ I`, and `t_s` for the rows `s ∈ S` of the block, with
  one mode `m₀`. The homogeneous polynomials of degree `b` in these letters are the restriction to `𝔤𝔩(M|L)` of the
  representation `Sym^b(V_S^*)`, where `V_S` is the defining representation of `𝔤𝔩(S)`.
* `dimLE_rowStep`: **the step for such a block**, where the bounds are understood as in `DimensionBounds`. The letter of
  the row `r` in the block has the weight `D - Γ(r)`. The equivariant maps for a representation `X` of the type `l` are
  bounded by those for representations of the types `ν` without the letters of the block, where `ν/l` is a horizontal
  strip. The weight of this step is `D (|ν| - |l|)`.
* `dimLE_branchStep`: **the step for a row `s` of the block**, which is removed from `S`. The equivariant maps for a
  representation `X` of the type `l` are bounded by those for representations of `𝔤𝔩(S ∖ s)` of the types `ν`, where
  `l/ν` is a horizontal strip. The weight of this step is `-Γ(s) (|l| - |ν|)`.

*Proofs.* The first step follows from the separation of the block and from the Pieri rule for `X ⊗ Sym^b(V_S^*)`. The
letter of the row `r` contributes `D - Γ(r)` to the weight. The corresponding variable has the weight `-1` for the index
`r`, so it contributes `-Γ(r)` to the weight of the basis vectors of the tensor product. The difference is `D` for every
letter. The second step is the branching rule. The diagonal matrix unit of the row `s` acts on the summand of the type
`ν` as the number `-(|l| - |ν|)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Weights that are combinations of the diagonal matrix units -/

section Weights

variable {K : Type*} [Field K] {R : Type*} [DecidableEq R] [Fintype R] {r : R → Parity} {J J' : Type*} (Γ : R → ℤ)

/-- **The weight of a basis vector** `j` of a representation of `𝔤𝔩(R)`: `∑_i Γ(i) wt_j(i)`. -/
def gapWeight (X : GlRep K r J) (j : J) : ℤ := ∑ i, Γ i * X.wt j i

/-- The operator of this weight is a combination of the diagonal matrix units. -/
theorem wtOp_gapWeight (X : GlRep K r J) (u : J →₀ K) :
    wtOp K (gapWeight Γ X) u = ∑ i, (Γ i : K) • X.op (i, i) u := by
  ext j
  rw [wtOp_apply, Finsupp.finsetSum_apply, gapWeight, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, op_diag_apply, smul_eq_mul]
  push_cast
  ring

/-- Homomorphisms commute with the operators of the weight. -/
theorem map_wtOp_gapWeight {X : GlRep K r J} {X' : GlRep K r J'} {g : (J →₀ K) →ₗ[K] (J' →₀ K)}
    (hg : ∀ x v, g (X.op x v) = X'.op x (g v)) (u : J →₀ K) :
    g (wtOp K (gapWeight Γ X) u) = wtOp K (gapWeight Γ X') (g u) := by
  rw [wtOp_gapWeight, wtOp_gapWeight, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hg]

end Weights

/-! ### Sets of rows -/

section Sets

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {n : ℕ} (p : I → Parity) (S : Finset (Row n I)) {J : Type*}

/-- The parities of the rows in the set `S`. -/
abbrev setPar : S → Parity := fun i => rowParity p i.1

variable {S} (hS : ∀ a, (.inr a : Row n I) ∈ S)

/-- The rows of `I` as elements of the set `S`. -/
def innerRow (a : I) : S := ⟨.inr a, hS a⟩

omit [DecidableEq I] in
/-- Different rows of `I` are different elements of `S`. -/
theorem innerRow_injective : Function.Injective (innerRow hS) := fun _ _ h => Sum.inr_injective (congrArg Subtype.val h)

variable {p}

/-- **The restriction to `𝔤𝔩(M|L)`** of a representation of `𝔤𝔩(S)`, where the set `S` contains all rows of `I`. -/
def setInner (X : GlRep K (setPar p S) J) : GlRep K p J := X.restrict (e := innerRow hS) (innerRow_injective hS)

end Sets

/-! ### The block of the letters `x_a` and `t_s` -/

section Block

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}
  {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S)

/-- The letter that belongs to a row: `t_s` for the row `s` of the block, and `x_a` for the row `a` of `I`. -/
def rowLetter : Row n I → Fin n ⊕ (I ⊕ I) := Sum.map id Sum.inl

omit [DecidableEq I] in
/-- Different rows have different letters. -/
theorem rowLetter_injective : Function.Injective (rowLetter (n := n) (I := I)) :=
  Function.injective_id.sumMap Sum.inl_injective

/-- **The block of the letters of the rows in `S`**, `t_s` for `s ∈ S` and `x_a` for `a ∈ I`, with the mode `m₀`. There
are maps from the algebra `F` of the letters to `Sym^b(V_S^*) ⊗ F`, `b = 0, 1, 2, …`, that separate these letters from
the others. The letters of `P` have negative modes, and `Q` contains all letters of `P` that do not belong to the block.
The weight of a monomial is the sum of the weights of its letters. -/
theorem exists_isSeparation_rows (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hP : ∀ x ∈ P, x.2 < 0) {m₀ : ℤ} (hPQ : ∀ x ∈ P, (∀ i ∈ S, x ≠ (rowLetter i, m₀)) → x ∈ Q) :
    ∃ C : ∀ b, LineFree K n p →ₗ[K] (SymIndex (setPar p S) b →₀ K) ⊗[K] LineFree K n p,
      IsSeparation δ P Q (fun b => setInner hS (sym K (setPar p S) b).twist)
        (fun _ s => ∑ i, (s.1 i : ℤ) * δ (rowLetter i.1) m₀) C := by
  have hγ : Function.Injective fun i : S => rowLetter i.1 := rowLetter_injective.comp Subtype.val_injective
  let T : GlRep K p (Σ b, SymIndex (setPar p S) b) := setInner hS (symAll K (setPar p S)).twist
  have hT : ∀ (x : I × I) u, T.op x u = -Parity.koszulSign K (p x.1) (p x.1 + p x.2) •
      (symAll K (setPar p S)).op (innerRow hS x.2, innerRow hS x.1) u := fun x u => twist_op _ _ u
  -- the images of the letters `x_a` under the matrix units
  let A : I × I → S → S →₀ K := fun x i => Sum.elim (fun _ => 0) (fun a => if x.1 = a then
    -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single (innerRow hS x.2) 1 else 0) i.1
  refine exists_isSeparation (K := K) (p := p) (r := setPar p S) hγ (fun i => ?_) (T := T) rfl
    (S := fun b => setInner hS (sym K (setPar p S) b).twist)
    (fun b => ⟨fun x => map_twist_op (isHom_sigmaProj (fun b => sym K (setPar p S) b) b).map_op
      (innerRow hS x.1, innerRow hS x.2), (isHom_sigmaProj (fun b => sym K (setPar p S) b) b).map_sign⟩)
    (fun x => by rw [hT, symAll_op_one, smul_zero]) (A := A) (fun x i u => ?_) (fun x i => ?_) (fun x a ha b hb => ?_)
    δ hP fun x hx h => hPQ x hx fun i hi hxi => ?_
  · obtain ⟨s | a, hi⟩ := i <;> rfl
  · -- the matrix units act on the variables as on the letters
    rw [hT, hT, symAll_op_mulAll, smul_add, map_smul, smul_comm (Parity.koszulSign K _ (setPar p S i)),
      Parity.add_comm (setPar p S (innerRow hS x.2))]
    refine congrArg₂ (· + ·) rfl ?_
    obtain ⟨s | a, hi⟩ := i
    · have h1 : innerRow hS x.1 ≠ ⟨.inl s, hi⟩ := fun h => Sum.inr_ne_inl (congrArg Subtype.val h)
      rw [ite_eq_right h1, smul_zero]
      exact (map_zero _).symm
    · change _ = Finsupp.linearCombination K _ (if x.1 = a then _ else 0)
      by_cases h1 : x.1 = a
      · subst h1
        rw [ite_eq_left (show innerRow hS x.1 = ⟨.inr x.1, hi⟩ from rfl), ite_eq_left rfl, map_smul,
          Finsupp.linearCombination_single, one_smul, Parity.koszulSign_comm]
      · have h2 : innerRow hS x.1 ≠ ⟨.inr a, hi⟩ := fun h => h1 (Sum.inr_injective (congrArg Subtype.val h))
        rw [ite_eq_right h1, ite_eq_right h2, smul_zero, map_zero]
  · obtain ⟨s | a, hi⟩ := i
    · exact Finsupp.mapDomain_zero.symm
    · change (if x.1 = a then -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single (Sum.inr (Sum.inl x.2)) 1
        else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = Finsupp.mapDomain _ (if x.1 = a then _ else 0)
      split_ifs
      · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
        rfl
      · rw [Finsupp.mapDomain_zero]
  · -- the other letters are mapped to combinations of the other letters
    rintro ⟨⟨r, hr⟩, rfl⟩
    rcases a with s | a | a
    · exact absurd hb (Finset.notMem_empty _)
    · exact ha ⟨innerRow hS a, rfl⟩
    · change _ ∈ (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)).support at hb
      split_ifs at hb
      · have h1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rcases r with s | c
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
      · exact absurd hb (Finset.notMem_empty _)
  · subst hxi
    rcases h with h | h
    · exact h rfl
    · exact h ⟨⟨i, hi⟩, rfl⟩

end Block

/-! ### The steps -/

section Steps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}
  {S S' : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S) (hS' : ∀ a, (.inr a : Row n I) ∈ S')
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {J J' : Type*} {X : GlRep K (setPar p S) J}
  {l : YoungDiagram} (hX : X.IsContravariant l) (Γ : Row n I → ℤ) {σ : GlRep K p J'} {w : ℤ} {A : Type*}
  {A' : YoungDiagram → Type*}
include hX

/-- **The step for the letters `x_a`, `t_s` with one mode.** Let `X` be a representation of `𝔤𝔩(S)` of contravariant
type `l`, and let the letter of every row `r ∈ S` with the mode `m₀` have the weight `D - Γ(r)`. The equivariant maps of
the weight `w` from `σ` to `X ⊗ F` with letters in `P` are bounded by those of the weights `w - D (|ν| - |l|)` from `σ`
to `X' ⊗ F` with letters in `Q`, where `X'` are representations of `𝔤𝔩(S)` of the contravariant types `ν`, for the Young
diagrams `ν` such that `ν/l` is a horizontal strip. The set `Q` contains all letters of `P` that do not belong to the
block. -/
theorem dimLE_rowStep {D m₀ : ℤ} (hδ : ∀ i ∈ S, δ (rowLetter i) m₀ = D - Γ i) (hP : ∀ x ∈ P, x.2 < 0)
    (hPQ : ∀ x ∈ P, (∀ i ∈ S, x ≠ (rowLetter i, m₀)) → x ∈ Q)
    (h : ∀ ν, IsHorizontalStrip l ν → ∀ (d : ℕ) (X' : GlRep K (setPar p S) (Fin d)), X'.IsContravariant ν →
      DimLE (weightMaps (lineOp n (setInner hS X')) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X'))
        (tensorIn _ (letterSpan _ Q)) σ (w - D * ((ν.card : ℤ) - l.card))) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip l ν}, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n (setInner hS X)) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X))
      (tensorIn _ (letterSpan _ P)) σ w) A := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨C, hC⟩ := exists_isSeparation_rows (K := K) (p := p) hS δ hP hPQ
  choose T hT d X' hX' g hg using fun b => hX.tensor_sym b
  obtain ⟨e, he⟩ := he
  refine .of_isSeparation hC (A' := fun b => Σ ν : T b, A' ν) (fun b => ?_)
    ⟨fun x => e ⟨⟨x.2.1, (hT x.1 _ x.2.1.2).1⟩, x.2.2⟩, he.comp ?_⟩
  · -- the Pieri rule
    refine .of_sum (X := fun ν => setInner hS (X' b ν)) (g b)
      ⟨fun x v => (hg b).map_op (innerRow hS x.1, innerRow hS x.2) v, (hg b).map_sign⟩
      (k' := fun ν => gapWeight (fun i => Γ i.1) (X' b ν)) (c := fun _ => D * b) (fun u s => ?_) (fun ν => ?_)
        ⟨id, Function.injective_id⟩
    · have h1 : (fun x : J × SymIndex (setPar p S) b => gapWeight (fun i : S => Γ i.1) X x.1 +
          ∑ i, (x.2.1 i : ℤ) * δ (rowLetter i.1) m₀) =
            fun x => gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist) x + D * b := by
        funext ⟨j, s⟩
        have h2 : ∀ i, (X.tensor (sym K (setPar p S) b).twist).wt (j, s) i = X.wt j i - s.1 i := fun i => by
          change X.wt j i + -(sym K (setPar p S) b).wt s i = _
          rw [sym_wt, sub_eq_add_neg]
        have h3 : (b : ℤ) = ∑ i, (s.1 i : ℤ) := by rw [← Nat.cast_sum, s.2.2]
        dsimp only
        rw [gapWeight, gapWeight, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2, hδ i.1 i.2]
        ring
      have h2 : wtOp K (fun x => gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist) x + D * b) u =
          wtOp K (gapWeight (fun i : S => Γ i.1) (X.tensor (sym K (setPar p S) b).twist)) u +
            ((D * b : ℤ) : K) • u := by
        ext x
        rw [wtOp_apply, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
      rw [h1, h2, map_add, map_smul]
      have h3 := map_wtOp_gapWeight (fun i : S => Γ i.1) (hg b).map_op u
      rw [LinearEquiv.coe_coe] at h3
      rw [h3, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
      rfl
    · have h1 : ((ν : YoungDiagram).card : ℤ) - l.card = b := by rw [(hT b ν ν.2).2]; push_cast; ring
      have h2 := h ν (hT b ν ν.2).1 _ (X' b ν) (hX' b ν)
      rwa [h1] at h2
  · rintro ⟨b, ⟨ν, hν⟩, x⟩ ⟨b', ⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl : b = b' := by
      have h4 := (hT b ν hν).2
      have h5 := (hT b' ν hν').2
      omega
    obtain rfl := eq_of_heq h3
    rfl

/-- **The step for a row `s` of the block.** Let `S` consist of the row `s` and of the rows in `S'`, and let `X` be a
representation of `𝔤𝔩(S)` of contravariant type `l`. The equivariant maps of the weight `w` from `σ` to `X ⊗ F` are
bounded by those of the weights `w + Γ(s) (|l| - |ν|)` from `σ` to `X' ⊗ F`, where `X'` are representations of `𝔤𝔩(S')`
of the contravariant types `ν`, for the Young diagrams `ν` such that `l/ν` is a horizontal strip. -/
theorem dimLE_branchStep {s : Fin n} (hs : (.inl s : Row n I) ∈ S) (hSS' : ∀ i, i ∈ S' ↔ i ≠ .inl s ∧ i ∈ S)
    (h : ∀ ν, IsHorizontalStrip ν l → ∀ (d : ℕ) (X' : GlRep K (setPar p S') (Fin d)), X'.IsContravariant ν →
      DimLE (weightMaps (lineOp n (setInner hS' X')) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X'))
        (tensorIn _ (letterSpan _ P)) σ (w + Γ (.inl s) * ((l.card : ℤ) - ν.card))) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip ν l}, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n (setInner hS X)) (modeEnergy n p δ (gapWeight (fun i => Γ i.1) X))
      (tensorIn _ (letterSpan _ P)) σ w) A := by
  have : CharZero K := algebraRat.charZero K
  -- the inclusion of the smaller set of rows
  let e₀ : S' → S := fun i => ⟨i.1, ((hSS' i.1).mp i.2).2⟩
  have he₀ : Function.Injective e₀ := fun i j hij => Subtype.ext (congrArg (fun x : S => x.1) hij)
  let z : S := ⟨.inl s, hs⟩
  have hz : ∀ i, i ≠ z ↔ i ∈ Set.range e₀ := fun i => by
    refine ⟨fun hi => ⟨⟨i.1, (hSS' i.1).mpr ⟨fun h => hi (Subtype.ext h), i.2⟩⟩, rfl⟩, ?_⟩
    rintro ⟨i, rfl⟩ h1
    exact ((hSS' i.1).mp i.2).1 (congrArg Subtype.val h1)
  obtain ⟨T, hT, d, X', Φ, hX', hΦ, hE⟩ := hX.restrict he₀ hz rfl
  obtain ⟨e, he⟩ := he
  refine .of_sum (N := T) (X := fun ν => setInner hS' (X' ν)) Φ
    ⟨fun x v => hΦ.map_op (innerRow hS' x.1, innerRow hS' x.2) v, hΦ.map_sign⟩
    (k' := fun ν => gapWeight (fun i => Γ i.1) (X' ν))
    (c := fun ν => -(Γ (.inl s) * ((l.card : ℤ) - (ν : YoungDiagram).card))) (fun u x => ?_) (fun ν => ?_)
    (A' := fun ν : T => A' ν) ⟨fun x => e ⟨⟨x.1, hT _ x.1.2⟩, x.2⟩, he.comp ?_⟩
  · -- the operator of the weight is the sum of the part for the row `s` and of the part for the other rows
    have h1 : wtOp K (gapWeight (fun i : S => Γ i.1) X) u = (Γ (.inl s) : K) • X.op (z, z) u +
        ∑ i : S', (Γ i.1 : K) • X.op (e₀ i, e₀ i) u := by
      have h2 : (Finset.univ : Finset S) = insert z (Finset.univ.image e₀) := by
        refine Finset.ext fun i => ⟨fun _ => ?_, fun _ => Finset.mem_univ i⟩
        by_cases hi : i = z
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · obtain ⟨j, hj⟩ := (hz i).mp hi
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      have h3 : z ∉ Finset.univ.image e₀ := fun h => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact (hz z).mpr ⟨j, hj⟩ rfl
      rw [wtOp_gapWeight, h2, Finset.sum_insert h3, Finset.sum_image fun i _ j _ h => he₀ h]
    have h2 : Φ (∑ i : S', (Γ i.1 : K) • X.op (e₀ i, e₀ i) u) =
        wtOp K (gapWeight (fun i : S' => Γ i.1) (sigma X')) (Φ u) := by
      rw [wtOp_gapWeight, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul Φ _ _).trans (congrArg _ (hΦ.map_op (i, i) u))
    rw [h1, map_add, map_smul, h2, Finsupp.add_apply, Finsupp.smul_apply, wtOp_apply, hE, smul_eq_mul]
    change _ + (gapWeight (fun i : S' => Γ i.1) (X' x.1) x.2 : K) * _ = _
    push_cast
    ring
  · rw [sub_neg_eq_add]
    exact h ν (hT ν ν.2) _ (X' ν) (hX' ν)
  · rintro ⟨⟨ν, hν⟩, x⟩ ⟨⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl := eq_of_heq h3
    rfl

end Steps

end W1Infinity.BRST.Hook
