module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineFree
public import VertexAlgebraTools.Representations.ContravariantTypes
public import VertexAlgebraTools.Representations.BlockSeparation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The letters of one mode in the free fields for the line spaces

Let `K` be a field of characteristic zero, and let `F = LineFree K n p` be the free supercommutative algebra of the
letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, `i = 1, 2, …`. The letters of a given mode `-i` form two blocks.

* The letters `y_a₍₋ᵢ₎`, `a ∈ I`, transform like the basis of the defining representation `V` of `𝔤𝔩(M|L)`.
* The letters `x_a₍₋ᵢ₎`, `a ∈ I`, and `t_k₍₋ᵢ₎`, `0 ≤ k < n`, together transform like the dual basis of the defining
  representation `V'` of `𝔤𝔩(M+n|L)`, restricted to `𝔤𝔩(M|L)`. The index set `R` of `𝔤𝔩(M+n|L)` consists of `n` even
  indices `z i` and of the images `ι a` of the indices of `𝔤𝔩(M|L)`. The letter `x_a` belongs to the index `ι a`, and
  the letter `t_k` to the index `z i` with `i = n - 1 - k`. In the applications `R` is the set of the rows of
  `𝔤𝔩(M+n|L)`, or `n = 0` and `R = I`.

So the polynomials in the letters of a block are the direct sum of the symmetric powers `Sym^b(V)`, or of the symmetric
powers `Sym^b(V'^*)`.

* `lineModes I n D E`: the set of the operators `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E`.
* `exists_colComponents`: for the block of the letters `y_a₍₋E₋₁₎` there are linear maps `C_b : F → Sym^b(V) ⊗ F`,
  `b = 0, 1, 2, …`, that commute with `𝔤𝔩(M|L)` and with the operators of the weight, where the monomials in `Sym^b(V)`
  have the weight `(n + E)b`. All these maps together are injective. If `f` is a polynomial in the letters `y_a₍₋ᵢ₎`
  with `i ≤ E + 1` and in the other letters, then the second factor of `C_b f` contains only letters `y_a₍₋ᵢ₎` with
  `i ≤ E`.
* `exists_rowComponents`: the same for the block of the letters `x_a₍₋D₋₁₎`, `t_k₍₋D₋₁₎`, with linear maps
  `C_b : F → Sym^b(V'^*) ⊗ F`. A monomial with the exponent `s` has the weight `∑_i (n - 1 - i) s(z i) + (D + 1)b`.

*Proof.* The maps `C_b` are the components of the separation of the block
(`VertexAlgebraTools.Representations.BlockSeparation`). The representation `Sym^b(V'^*)` is the twist of `Sym^b(V')` by
the supertranspose. Its matrix units act on the variables as the matrix units of `𝔤𝔩(M|L)` act on the letters `x_a` and
`t_k`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Projections to the summands -/

/-- Let `g` be an isomorphism from `V` to a direct sum. A vector of `V ⊗ F` is zero if its images under the projections
of `V` to all summands are zero. -/
theorem eq_zero_of_map_sigmaProj {K : Type*} [Field K] {J F : Type*} [AddCommGroup F] [Module K F] {κ : Type*}
    {L : κ → Type*} (g : (J →₀ K) ≃ₗ[K] ((Σ k, L k) →₀ K)) {y : (J →₀ K) ⊗[K] F}
    (hy : ∀ k, TensorProduct.map (sigmaProj K L k ∘ₗ g.toLinearMap) LinearMap.id y = 0) : y = 0 :=
  eq_zero_of_map_id (fun _ hv => g.map_eq_zero_iff.mp (Finsupp.ext fun x => DFunLike.congr_fun (hv x.1) x.2)) hy

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type*} [DecidableEq I] {n : ℕ}

/-! ### Sets of letters -/

variable (I n) in
omit [DecidableEq I] in
/-- The creation operators `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `1 ≤ i ≤ D` and `y_a₍₋ᵢ₎` with `1 ≤ i ≤ E`. -/
def lineModes (D E : ℕ) : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  {x | x.2 < 0 ∧ -((Sum.elim (fun _ => D) (Sum.elim (fun _ => D) fun _ => E) x.1 : ℕ) : ℤ) ≤ x.2}

omit [DecidableEq I] in
/-- There are no operators for `D = E = 0`. -/
theorem lineModes_zero : lineModes I n 0 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨k | a | a, m⟩ ⟨h1, h2⟩
  all_goals
    dsimp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    omega

/-! ### Components of the separation of a block -/

section Components

variable {p : I → Parity} {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity} {c : Fin n ⊕ (I ⊕ I) → Option R}
  {m₀ : ℤ}

/-- **The components of the separation of a block.** Suppose that the matrix units act on the variables of the block as
on the letters of the block, by the representation `T` on the polynomials in these variables. Then for every degree `b`
there is a linear map from the algebra `F` of the letters to `Sym^b ⊗ F` that commutes with `𝔤𝔩(M|L)` and with the
operators of the weight, and all these maps together are injective. The second factor of the image does not contain the
letters of the block. -/
private theorem exists_components (hc : ∀ a r, c a = some r → linePar n p a = q r) {c' : R → Fin n ⊕ (I ⊕ I)}
    (hc' : ∀ a r, c a = some r ↔ a = c' r) {T : GlRep K p (Σ b, SymIndex q b)} (hT : T.par = (symAll K q).par)
    {X : ∀ b, GlRep K p (SymIndex q b)} (hX : ∀ b, T.IsHom (X b) (sigmaProj K (fun b => SymIndex q b) b))
    (hT0 : ∀ x, T.op x (Finsupp.single (symOne q) 1) = 0)
    (hT1 : ∀ x a r u, c a = some r → T.op x (mulAll K q r u) =
      Parity.koszulSign K (p x.1 + p x.2) (q r) • mulAll K q r (T.op x u) +
        Finsupp.linearCombination K (fun b => (c b).elim 0 fun r => mulAll K q r u) (lineAct K n p x a))
    (hT2 : ∀ x a r, c a = some r → ∀ b ∈ (lineAct K n p x a).support, c b ≠ none)
    (hT3 : ∀ x a, c a = none → ∀ b ∈ (lineAct K n p x a).support, c b = none) {κ : R → ℤ}
    (hκ : ∀ a r, c a = some r → (lineWeight K n p).deg a m₀ = κ r) {D E D' E' : ℕ}
    (hP : ∀ x ∈ lineModes I n D E, blockVar c m₀ x.1 x.2 = none → x ∈ lineModes I n D' E') :
    ∃ C : ∀ b, LineFree K n p →ₗ[K] (SymIndex q b →₀ K) ⊗[K] LineFree K n p,
      (∀ f, (∀ b, C b f = 0) → f = 0) ∧ (∀ b x f, C b (lineDer K n p x f) = lineOp n (X b) x (C b f)) ∧
        (∀ b f, C b ((lineWeight K n p).energy f) =
          lineEnergy n p (fun s : SymIndex q b => ∑ i, (s.1 i : ℤ) * κ i) (C b f)) ∧
          ∀ b, ∀ f ∈ letterSpan (commOPE K (linePar n p)) (lineModes I n D E),
            C b f ∈ tensorIn _ (letterSpan (commOPE K (linePar n p)) (lineModes I n D' E')) := by
  let P : ∀ b, ((Σ b, SymIndex q b) →₀ K) ⊗[K] LineFree K n p →ₗ[K] (SymIndex q b →₀ K) ⊗[K] LineFree K n p := fun b =>
    TensorProduct.map (sigmaProj K (fun b => SymIndex q b) b) LinearMap.id
  have hs : ∀ s, T.signOp s = (symAll K q).signOp s := fun s => by
    unfold signOp
    rw [hT]
  -- the separation of the block commutes with the matrix units
  have h1 : ∀ x f, separation K m₀ hc (lineDer K n p x f) = lineOp n T x (separation K m₀ hc f) := fun x f => by
    refine (separation_derivation hc (π := p x.1 + p x.2) (E := T.op x) (A := fun a _ => lineAct K n p x a) (hT0 x)
      (lineDer_vac K n p x) (fun s u => ?_) (fun a m v _ => lineDer_op K n p x a m v)
        (fun a _ => lineAct_par K n p x a) (hT1 x) (hT2 x) (hT3 x) f).trans ?_
    · rw [← hs, op_signOp]
    · rw [← hs]
      rfl
  refine ⟨fun b => P b ∘ₗ separation K m₀ hc, fun f hf => ?_, fun b x f => ?_, fun b f => ?_, fun b f hf => ?_⟩
  · exact separation_injective (m₀ := m₀) hc hc'
      ((eq_zero_of_map_sigmaProj (LinearEquiv.refl K _) hf).trans (map_zero _).symm)
  · rw [LinearMap.comp_apply, h1, LinearMap.comp_apply]
    generalize separation K m₀ hc f = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u f =>
      rw [lineOp_tmul, map_add]
      simp only [P, TensorProduct.map_tmul, lineOp_tmul, LinearMap.id_apply]
      rw [(hX b).map_op, (hX b).map_signOp]
  · rw [LinearMap.comp_apply, separation_energy hc _ hκ, LinearMap.comp_apply]
    generalize separation K m₀ hc f = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [← hx, ← hy]; abel
    | tmul u f =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, map_add]
      simp only [P, TensorProduct.map_tmul, lineEnergy_tmul, LinearMap.id_apply]
      congr 2
      ext s
      rw [sigmaProj_apply, wtOp_apply, wtOp_apply]
      rfl
  · exact map_mem_tensorIn _ (fun f hf => hf) (separation_mem hc (P := lineModes I n D E) (fun x hx => hx.1) hP hf)

end Components

/-! ### The letters `y_a` -/

section Columns

variable {p : I → Parity} [Fintype I]

/-- The block of the letters `y_a`: the letter `y_a` has the number `a`. -/
def colVar : Fin n ⊕ (I ⊕ I) → Option I := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)

/-- **The letters `y_a₍₋E₋₁₎`.** For every `b` there is a linear map from the algebra `F` of the letters to
`Sym^b(V) ⊗ F` that commutes with `𝔤𝔩(M|L)`. It respects the weights, where all monomials in `Sym^b(V)` have the weight
`(n + E)b`. All these maps together are injective. They map the polynomials in the operators `y_a₍₋ᵢ₎` with `i ≤ E + 1`
and in the operators `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D` to `Sym^b(V) ⊗ F'`, where `F'` consists of the polynomials in
these operators in which `i ≤ E` for the `y_a₍₋ᵢ₎`. -/
theorem exists_colComponents (n : ℕ) (p : I → Parity) (D E : ℕ) :
    ∃ C : ∀ b, LineFree K n p →ₗ[K] (SymIndex p b →₀ K) ⊗[K] LineFree K n p,
      (∀ f, (∀ b, C b f = 0) → f = 0) ∧ (∀ b x f, C b (lineDer K n p x f) = lineOp n (sym K p b) x (C b f)) ∧
        (∀ b f, C b ((lineWeight K n p).energy f) =
          lineEnergy n p (fun _ : SymIndex p b => ((n + E) * b : ℕ)) (C b f)) ∧
          ∀ b, ∀ f ∈ letterSpan (commOPE K (linePar n p)) (lineModes I n D (E + 1)),
            C b f ∈ tensorIn _ (letterSpan (commOPE K (linePar n p)) (lineModes I n D E)) := by
  have hc : ∀ (a : Fin n ⊕ (I ⊕ I)) r, colVar a = some r ↔ a = .inr (.inr r) := by
    rintro (k | a | a) r <;> simp [colVar]
  -- the matrix units act on the variables as on the letters `y_a`
  have h1 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)) r u, colVar a = some r → (symAll K p).op x (mulAll K p r u) =
      Parity.koszulSign K (p x.1 + p x.2) (p r) • mulAll K p r ((symAll K p).op x u) +
        Finsupp.linearCombination K (fun b => (colVar b).elim 0 fun r => mulAll K p r u) (lineAct K n p x a) := by
    intro x a r u h
    rw [(hc a r).mp h, symAll_op_mulAll]
    congr 1
    change _ = Finsupp.linearCombination K _ (if x.2 = r then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else 0)
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
      rfl
    · rw [map_zero]
  -- the action does not mix the letters `y_a` with the other letters
  have h2 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)) r, colVar a = some r →
      ∀ b ∈ (lineAct K n p x a).support, colVar b ≠ none := by
    intro x a r h b hb
    rw [(hc a r).mp h] at hb
    change b ∈ (if x.2 = r then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)).support at hb
    split_ifs at hb
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
      exact Option.some_ne_none _
    · exact absurd hb (Finset.notMem_empty _)
  have h3 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)), colVar a = none →
      ∀ b ∈ (lineAct K n p x a).support, colVar b = none := by
    intro x a h b hb
    rcases a with k | a | a
    · exact absurd hb (Finset.notMem_empty _)
    · change b ∈ (if x.1 = a then _ • Finsupp.single (Sum.inr (Sum.inl x.2)) 1 else (0 : _ →₀ K)).support at hb
      split_ifs at hb
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hb))]
        rfl
      · exact absurd hb (Finset.notMem_empty _)
    · exact absurd h (Option.some_ne_none a)
  -- the letters `y_a₍₋E₋₁₎` have the weight `n + E`
  have h4 : ∀ (a : Fin n ⊕ (I ⊕ I)) r, colVar a = some r →
      (lineWeight K n p).deg a (-((E : ℤ) + 1)) = ((n + E : ℕ) : ℤ) := by
    intro a r h
    rw [(hc a r).mp h]
    change ((n : ℕ) : ℤ) - (1 : ℕ) * (-((E : ℤ) + 1) + 1) = _
    push_cast
    ring
  -- without these letters only the letters with `i ≤ E` remain
  have h5 : ∀ x ∈ lineModes I n D (E + 1), blockVar colVar (-((E : ℤ) + 1)) x.1 x.2 = none →
      x ∈ lineModes I n D E := by
    rintro ⟨a, m⟩ ⟨h1, h2⟩ h3
    refine ⟨h1, ?_⟩
    rw [blockVar_eq_none] at h3
    rcases a with k | a | a
    · exact h2
    · exact h2
    · have h4 : m ≠ -((E : ℤ) + 1) := fun h => Option.some_ne_none a (h3 h)
      dsimp only [Sum.elim_inr] at h2 ⊢
      push_cast at h2
      omega
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_components (fun a r h => by rw [(hc a r).mp h]; rfl) hc (T := symAll K p) rfl
    (X := fun b => sym K p b) (fun b => isHom_sigmaProj _ b) (symAll_op_one K p) h1 h2 h3 h4 h5
  refine ⟨C, c1, c2, fun b f => (c3 b f).trans ?_, c4⟩
  congr 2
  funext s
  rw [← Finset.sum_mul, ← Nat.cast_sum, s.2.2]
  push_cast
  ring

end Columns

/-! ### The letters `x_a` and `t_k` -/

section Rows

variable {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity} (z : Fin n → R) (ι : I → R)

/-- **The block of the letters `t_k` and `x_a`.** The index set `R` consists of the indices `z i`, `0 ≤ i < n`, and of
the images `ι a` of the indices of `𝔤𝔩(M|L)`. The letter `x_a` has the number `ι a`, and the letter `t_k` has the number
`z i` with `i = n - 1 - k`. -/
def rowVar : Fin n ⊕ (I ⊕ I) → Option R :=
  Sum.elim (fun k => some (z k.rev)) (Sum.elim (fun a => some (ι a)) fun _ => none)

variable {z ι} (h : Function.Bijective (Sum.elim z ι)) (hz : ∀ i, q (z i) = .even)
include h

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- Every index `r ∈ R` is the number of exactly one of the letters `t_k` and `x_a`. -/
private theorem exists_rowVar : ∃ c' : R → Fin n ⊕ (I ⊕ I), ∀ a r, rowVar z ι a = some r ↔ a = c' r := by
  have h1 : ∀ r, ∃ a, rowVar z ι a = some r := fun r => by
    obtain ⟨i | a, rfl⟩ := h.2 r
    · exact ⟨.inl i.rev, congrArg (fun i => some (z i)) i.rev_rev⟩
    · exact ⟨.inr (.inl a), rfl⟩
  choose c' hc' using h1
  refine ⟨c', fun a r => ⟨fun h2 => ?_, fun h2 => h2 ▸ hc' r⟩⟩
  have h3 := h2.trans (hc' r).symm
  generalize c' r = a' at h3
  rcases a with k | a | a <;> rcases a' with k' | a' | a'
  · have h4 := h.1 (a₁ := .inl k.rev) (a₂ := .inl k'.rev) (Option.some_injective _ h3)
    rw [Fin.rev_injective (Sum.inl_injective h4)]
  · exact absurd (h.1 (a₁ := .inl k.rev) (a₂ := .inr a') (Option.some_injective _ h3)) Sum.inl_ne_inr
  · exact absurd h3 (Option.some_ne_none _)
  · exact absurd (h.1 (a₁ := .inr a) (a₂ := .inl k'.rev) (Option.some_injective _ h3)) Sum.inr_ne_inl
  · have h4 := h.1 (a₁ := .inr a) (a₂ := .inr a') (Option.some_injective _ h3)
    rw [Sum.inr_injective h4]
  · exact absurd h3 (Option.some_ne_none _)
  all_goals exact absurd h2 (Option.some_ne_none _).symm

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- If the index set `R` is the disjoint union of the `n` indices `z i` and of the images `ι a` of the indices of
`𝔤𝔩(M|L)`, then the map `ι` is injective. -/
theorem injective_of_elim : Function.Injective ι := h.1.comp Sum.inr_injective

include hz

/-- **The letters `x_a₍₋D₋₁₎` and `t_k₍₋D₋₁₎`** together transform like the dual basis of the defining representation
`V'` of `𝔤𝔩(M+n|L)`. For every `b` there is a linear map from the algebra `F` of the letters to `Sym^b(V'^*) ⊗ F` that
commutes with `𝔤𝔩(M|L)`. It respects the weights, where a monomial `s` in `Sym^b(V'^*)` has the weight
`∑_i (n - 1 - i) s(z i) + (D + 1)b`. All these maps together are injective. They map the polynomials in the operators
`t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D + 1` and in the operators `y_a₍₋ᵢ₎` with `i ≤ E` to `Sym^b(V'^*) ⊗ F'`, where `F'`
consists of the polynomials in these operators in which `i ≤ D` for the `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`. -/
theorem exists_rowComponents (D E : ℕ) :
    ∃ C : ∀ b, LineFree K n (q ∘ ι) →ₗ[K] (SymIndex q b →₀ K) ⊗[K] LineFree K n (q ∘ ι),
      (∀ f, (∀ b, C b f = 0) → f = 0) ∧ (∀ b x f, C b (lineDer K n (q ∘ ι) x f) =
        lineOp n ((sym K q b).twist.restrict (injective_of_elim h)) x (C b f)) ∧
        (∀ b f, C b ((lineWeight K n (q ∘ ι)).energy f) = lineEnergy n (q ∘ ι) (fun s : SymIndex q b =>
          ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * (s.1 (z i) : ℤ) + ((D + 1) * b : ℕ)) (C b f)) ∧
          ∀ b, ∀ f ∈ letterSpan (commOPE K (linePar n (q ∘ ι))) (lineModes I n (D + 1) E),
            C b f ∈ tensorIn _ (letterSpan (commOPE K (linePar n (q ∘ ι))) (lineModes I n D E)) := by
  obtain ⟨c', hc'⟩ := exists_rowVar h
  have hι := injective_of_elim h
  have hzι : ∀ i a, z i ≠ ι a := fun i a e => Sum.inl_ne_inr (h.1 (a₁ := .inl i) (a₂ := .inr a) e)
  have hzz : Function.Injective z := h.1.comp Sum.inl_injective
  let T : GlRep K (q ∘ ι) (Σ b, SymIndex q b) := (symAll K q).twist.restrict hι
  have hT : ∀ (x : I × I) u, T.op x u = -Parity.koszulSign K (q (ι x.1)) (q (ι x.1) + q (ι x.2)) •
      (symAll K q).op (ι x.2, ι x.1) u := fun x u => twist_op _ _ u
  -- the matrix units act on the variables as on the letters
  have h1 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)) r u, rowVar z ι a = some r → T.op x (mulAll K q r u) =
      Parity.koszulSign K ((q ∘ ι) x.1 + (q ∘ ι) x.2) (q r) • mulAll K q r (T.op x u) +
        Finsupp.linearCombination K (fun b => (rowVar z ι b).elim 0 fun r => mulAll K q r u)
          (lineAct K n (q ∘ ι) x a) := by
    intro x a r u ha
    rw [hT, hT, symAll_op_mulAll, smul_add, map_smul, smul_comm (Parity.koszulSign K _ (q r)),
      Parity.add_comm (q (ι x.2))]
    refine congrArg (fun y : (Σ b, SymIndex q b) →₀ K => _ + y) ?_
    rcases a with k | a | a
    · obtain rfl := Option.some_injective _ ha
      rw [ite_eq_right (hzι _ _).symm, smul_zero]
      exact (map_zero _).symm
    · obtain rfl := Option.some_injective _ ha
      change _ = Finsupp.linearCombination K _ (if x.1 = a then _ • Finsupp.single (Sum.inr (Sum.inl x.2)) 1 else 0)
      by_cases hx : x.1 = a
      · rw [ite_eq_left hx, ite_eq_left (congrArg ι hx), map_smul, Finsupp.linearCombination_single, one_smul,
          Parity.koszulSign_comm, ← hx]
        rfl
      · rw [ite_eq_right hx, ite_eq_right fun e => hx (hι e), smul_zero, map_zero]
    · exact absurd ha (Option.some_ne_none _).symm
  -- the action does not mix the letters `t_k`, `x_a` with the letters `y_a`
  have h2 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)) r, rowVar z ι a = some r →
      ∀ b ∈ (lineAct K n (q ∘ ι) x a).support, rowVar z ι b ≠ none := by
    intro x a r ha b hb
    rcases a with k | a | a
    · exact absurd hb (Finset.notMem_empty _)
    · change b ∈ (if x.1 = a then _ • Finsupp.single (Sum.inr (Sum.inl x.2)) 1 else (0 : _ →₀ K)).support at hb
      split_ifs at hb
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hb))]
        exact Option.some_ne_none _
      · exact absurd hb (Finset.notMem_empty _)
    · exact absurd ha (Option.some_ne_none _).symm
  have h3 : ∀ (x : I × I) (a : Fin n ⊕ (I ⊕ I)), rowVar z ι a = none →
      ∀ b ∈ (lineAct K n (q ∘ ι) x a).support, rowVar z ι b = none := by
    intro x a ha b hb
    rcases a with k | a | a
    · exact absurd ha (Option.some_ne_none _)
    · exact absurd ha (Option.some_ne_none _)
    · change b ∈ (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)).support at hb
      split_ifs at hb
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        rfl
      · exact absurd hb (Finset.notMem_empty _)
  -- the weights of the variables
  let κ : R → ℤ := fun r => (D : ℤ) + 1 + ∑ i : Fin n, if z i = r then (n : ℤ) - 1 - (i : ℕ) else 0
  have h4 : ∀ (a : Fin n ⊕ (I ⊕ I)) r, rowVar z ι a = some r →
      (lineWeight K n (q ∘ ι)).deg a (-((D : ℤ) + 1)) = κ r := by
    intro a r ha
    rcases a with k | a | a
    · obtain rfl := Option.some_injective _ ha
      have h5 : ∀ i : Fin n, (if z i = z k.rev then (n : ℤ) - 1 - (i : ℕ) else 0) =
          if i = k.rev then (n : ℤ) - 1 - (i : ℕ) else 0 := fun i => by
        by_cases hi : i = k.rev
        · rw [ite_eq_left hi, ite_eq_left (congrArg z hi)]
        · rw [ite_eq_right hi, ite_eq_right fun e => hi (hzz e)]
      change ((k + 1 : ℕ) : ℤ) - (1 : ℕ) * (-((D : ℤ) + 1) + 1) = (D : ℤ) + 1 + _
      rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Fin.val_rev]
      have := k.2
      push_cast
      omega
    · obtain rfl := Option.some_injective _ ha
      change ((1 : ℕ) : ℤ) - (1 : ℕ) * (-((D : ℤ) + 1) + 1) = (D : ℤ) + 1 + _
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hzι i a)]
      push_cast
      ring
    · exact absurd ha (Option.some_ne_none _).symm
  -- without the letters of the block only the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D` remain
  have h5 : ∀ x ∈ lineModes I n (D + 1) E, blockVar (rowVar z ι) (-((D : ℤ) + 1)) x.1 x.2 = none →
      x ∈ lineModes I n D E := by
    rintro ⟨a, m⟩ ⟨h1, h2⟩ h3
    refine ⟨h1, ?_⟩
    rw [blockVar_eq_none] at h3
    rcases a with k | a | a
    · have h4 : m ≠ -((D : ℤ) + 1) := fun h => Option.some_ne_none _ (h3 h)
      dsimp only [Sum.elim_inl] at h2 ⊢
      push_cast at h2
      omega
    · have h4 : m ≠ -((D : ℤ) + 1) := fun h => Option.some_ne_none _ (h3 h)
      dsimp only [Sum.elim_inr, Sum.elim_inl] at h2 ⊢
      push_cast at h2
      omega
    · exact h2
  -- the parities of the letters
  have h6 : ∀ (a : Fin n ⊕ (I ⊕ I)) r, rowVar z ι a = some r → linePar n (q ∘ ι) a = q r := by
    intro a r ha
    rcases a with k | a | a
    · obtain rfl := Option.some_injective _ ha
      exact (hz _).symm
    · obtain rfl := Option.some_injective _ ha
      rfl
    · exact absurd ha (Option.some_ne_none _).symm
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_components h6 hc' (T := T) rfl (X := fun b => (sym K q b).twist.restrict hι)
    (fun b => ⟨fun x => map_twist_op (isHom_sigmaProj (fun b => sym K q b) b).map_op (ι x.1, ι x.2),
      (isHom_sigmaProj (fun b => sym K q b) b).map_sign⟩)
    (fun x => by rw [hT, symAll_op_one, smul_zero]) h1 h2 h3 h4 h5
  refine ⟨C, c1, c2, fun b f => (c3 b f).trans ?_, c4⟩
  congr 2
  funext s
  -- the weight of the monomial `s` is the sum of the weights of its variables
  have h7 : ∀ r, (s.1 r : ℤ) * κ r = ((D : ℤ) + 1) * s.1 r +
      ∑ i : Fin n, if z i = r then ((n : ℤ) - 1 - (i : ℕ)) * s.1 r else 0 := fun r => by
    simp only [κ, mul_add, Finset.mul_sum, mul_ite, mul_zero]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun r _ => h7 r, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, s.2.2,
    Finset.sum_comm, add_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  ring

end Rows

end W1Infinity.BRST
