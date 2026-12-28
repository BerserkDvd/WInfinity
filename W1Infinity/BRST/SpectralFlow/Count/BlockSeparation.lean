module

public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps

import Mathlib.Logic.Function.Basic

/-!
# The separation of a block of letters, for general weights and sets of letters

Let `F` be the algebra of the letters `t_s₍ₘ₎`, `x_a₍ₘ₎`, `y_a₍ₘ₎` (`LineFree`). Choose a mode `m₀ < 0` and some of the
letters. The polynomials in the letters `c₍ₘ₀₎` of this block are the direct sum of the spaces `Sym^b` of the
homogeneous polynomials of degree `b = 0, 1, 2, …`. If the action of `𝔤𝔩(M|L)` does not mix the letters of the block
with the other letters, then these spaces are representations of `𝔤𝔩(M|L)`. This file contains the linear maps
`C_b : F → Sym^b ⊗ F` that separate the letters of the block from the other ones. The field has characteristic zero.

* `IsSeparation δ P Q S κ C`: the properties of such a family of maps, for weights `δ` of the letters. All maps `C_b`
  together are injective. They commute with `𝔤𝔩(M|L)`, where the first factor is the representation `S b`, and with the
  operators of the weights, where the basis vectors of `S b` have the weights `κ b`. They map the polynomials in the
  letters of `P` to `S b ⊗ F'`, where `F'` consists of the polynomials in the letters of `Q`.
* `exists_isSeparation`: **the separation of a block.** The set `Q` contains the letters of `P` that do not belong to
  the block.
* `exists_isSeparation_y`: the block of the letters `y_a₍ₘ₀₎`, `a ∈ I`. Here `S b` is the symmetric power `Sym^b(V)` of
  the defining representation.

*Proof.* The maps `C_b` are the components of the linear map `separation` of `LetterBlocks`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-- **The separation of a block of letters.** The maps `C b` from the algebra `F` of the letters to `S b ⊗ F` have the
following properties. All these maps together are injective. They commute with the action of `𝔤𝔩(M|L)` and with the
operators of the weights, where the letters have the weights `δ` and the basis vectors of `S b` the weights `κ b`. The
second factor of the image of a polynomial in the letters of `P` contains only letters of `Q`. -/
structure IsSeparation (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) (P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)) {β : Type*} {B : β → Type*}
    (S : ∀ b, GlRep K p (B b)) (κ : ∀ b, B b → ℤ)
    (C : ∀ b, LineFree K n p →ₗ[K] (B b →₀ K) ⊗[K] LineFree K n p) : Prop where
  /-- All maps together are injective. -/
  eq_zero : ∀ f, (∀ b, C b f = 0) → f = 0
  /-- The maps commute with the action of `𝔤𝔩(M|L)`. -/
  lineDer : ∀ b x f, C b (lineDer K n p x f) = lineOp n (S b) x (C b f)
  /-- The maps commute with the operators of the weights. -/
  degOp : ∀ b f, C b (degOp (commOPE_isDegree δ) f) = modeEnergy n p δ (κ b) (C b f)
  /-- The letters of the second factor. -/
  mem : ∀ b, ∀ f ∈ letterSpan _ P, C b f ∈ tensorIn _ (letterSpan _ Q)

section Block

variable {R : Type*} [Fintype R] [DecidableEq R] {r : R → Parity} [CharZero K]

/-- **The separation of a block.** Let the block consist of different letters `γ i`, `i ∈ R`, with the mode `m₀`.
Suppose that the matrix units map the letters of the block to combinations of such letters (`hA`), and the other letters
to combinations of the other letters (`hA'`). Let `T` be the representation on the polynomials in the variables of the
block that is given by this action (`hT0`, `hT1`), and let `S b` be the representation on the polynomials of degree `b`.
Let the letters of `P` have negative modes, and let `Q` contain all letters of `P` that do not belong to the block. Then
there are maps `C b` that separate the block. The weight of a monomial is the sum of the weights of its letters. -/
theorem exists_isSeparation {γ : R → Fin n ⊕ (I ⊕ I)} (hγ : Function.Injective γ) (hr : ∀ i, linePar n p (γ i) = r i)
    {T : GlRep K p (Σ b, SymIndex r b)} (hT : T.par = (symAll K r).par) {S : ∀ b, GlRep K p (SymIndex r b)}
    (hS : ∀ b, T.IsHom (S b) (sigmaProj K (fun b => SymIndex r b) b))
    (hT0 : ∀ x, T.op x (Finsupp.single (symOne r) 1) = 0) {A : I × I → R → R →₀ K}
    (hT1 : ∀ x i u, T.op x (mulAll K r i u) = Parity.koszulSign K (p x.1 + p x.2) (r i) • mulAll K r i (T.op x u) +
      Finsupp.linearCombination K (fun j => mulAll K r j u) (A x i))
    (hA : ∀ x i, lineAct K n p x (γ i) = (A x i).mapDomain γ)
    (hA' : ∀ x a, a ∉ Set.range γ → ∀ b ∈ (lineAct K n p x a).support, b ∉ Set.range γ)
    (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hP : ∀ x ∈ P, x.2 < 0) {m₀ : ℤ}
    (hPQ : ∀ x ∈ P, x.2 ≠ m₀ ∨ x.1 ∉ Set.range γ → x ∈ Q) :
    ∃ C : ∀ b, LineFree K n p →ₗ[K] (SymIndex r b →₀ K) ⊗[K] LineFree K n p,
      IsSeparation δ P Q S (fun _ s => ∑ i, (s.1 i : ℤ) * δ (γ i) m₀) C := by
  -- the letters of the block with their numbers
  let c : Fin n ⊕ (I ⊕ I) → Option R := Function.partialInv γ
  have hc : ∀ a i, c a = some i ↔ a = γ i := fun a i => (hγ.isPartialInv i a).trans eq_comm
  have hc0 : ∀ a, c a = none ↔ a ∉ Set.range γ := fun a => by
    rw [Option.eq_none_iff_forall_ne_some]
    exact ⟨fun h ⟨i, hi⟩ => h i ((hc a i).mpr hi.symm), fun h i hi => h ⟨i, ((hc a i).mp hi).symm⟩⟩
  have hcr : ∀ a i, c a = some i → linePar n p a = r i := fun a i h => by rw [(hc a i).mp h, hr]
  have hs : ∀ s, T.signOp s = (symAll K r).signOp s := fun s => by
    unfold signOp
    rw [hT]
  have hA1 : ∀ x i, ∀ b ∈ (lineAct K n p x (γ i)).support, c b ≠ none := fun x i b hb => by
    classical
    rw [hA] at hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
    rw [(hc _ j).mpr rfl]
    exact Option.some_ne_none j
  -- the separation commutes with the matrix units
  have h1 : ∀ x f, separation K m₀ hcr (BRST.lineDer K n p x f) = lineOp n T x (separation K m₀ hcr f) := fun x f => by
    refine (separation_derivation hcr (π := p x.1 + p x.2) (E := T.op x) (A := fun a _ => lineAct K n p x a) (hT0 x)
      (lineDer_vac K n p x) (fun s u => ?_) (fun a m v _ => lineDer_op K n p x a m v)
        (fun a _ => lineAct_par K n p x a) (fun a i u h => ?_) (fun a i h => ?_) (fun a h b hb => ?_) f).trans ?_
    · rw [← hs, op_signOp]
    · rw [hT1, (hc a i).mp h, hA, Finsupp.linearCombination_mapDomain]
      refine congrArg₂ (· + ·) rfl (congrArg (fun g => Finsupp.linearCombination K g (A x i)) (funext fun j => ?_))
      rw [Function.comp_apply, (hc _ j).mpr rfl]
      rfl
    · rw [(hc a i).mp h]
      exact hA1 x i
    · exact (hc0 b).mpr (hA' x a ((hc0 a).mp h) b hb)
    · rw [← hs]
      rfl
  -- the separation commutes with the operators of the weights
  have h2 : ∀ f, separation K m₀ hcr (LinearOPE.degOp (commOPE_isDegree δ) f) =
      TensorProduct.map (wtOp K fun s : Σ b, SymIndex r b => ∑ i, (s.2.1 i : ℤ) * δ (γ i) m₀) LinearMap.id
        (separation K m₀ hcr f) +
          TensorProduct.map LinearMap.id (LinearOPE.degOp (commOPE_isDegree δ)) (separation K m₀ hcr f) := fun f => by
    have h0 : (symAll K r).signOp .even = LinearMap.id := LinearMap.ext (symAll K r).signOp_even
    rw [separation_derivation hcr (π := .even) (D := LinearOPE.degOp (commOPE_isDegree δ))
      (E := wtOp K fun s : Σ b, SymIndex r b => ∑ i, (s.2.1 i : ℤ) * δ (γ i) m₀)
      (A := fun a m => Finsupp.single a ((δ a m : ℤ) : K)) ?_ (degOp_vac _) ?_ ?_ ?_ ?_ ?_ ?_ f, h0]
    · rw [wtOp, Finsupp.linearCombination_single, one_smul]
      have h3 : ∑ i, (((symOne r).2.1 i : ℕ) : ℤ) * δ (γ i) m₀ = 0 := Finset.sum_eq_zero fun i _ => by
        change ((0 : ℕ) : ℤ) * δ (γ i) m₀ = 0
        simp
      rw [h3, Int.cast_zero, Finsupp.single_zero]
    · intro s u
      rw [wtOp_signOp, Parity.koszulSign_even_right, one_smul]
    · intro a m v _
      rw [Parity.koszulSign_even_left, one_smul, degOp_op, Finsupp.linearCombination_single, add_comm]
    · intro a m b hb
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), Parity.add_even]
    · intro a i u h
      rw [Parity.koszulSign_even_left, one_smul, Finsupp.linearCombination_single, wtOp_mulAll, h, (hc a i).mp h]
      rfl
    · intro a i h b hb
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), h]
      exact Option.some_ne_none i
    · intro a h b hb
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb), h]
  -- the components
  let π : ∀ b, ((Σ b, SymIndex r b) →₀ K) ⊗[K] LineFree K n p →ₗ[K] (SymIndex r b →₀ K) ⊗[K] LineFree K n p := fun b =>
    TensorProduct.map (sigmaProj K (fun b => SymIndex r b) b) LinearMap.id
  refine ⟨fun b => π b ∘ₗ separation K m₀ hcr, fun f hf => ?_, fun b x f => ?_, fun b f => ?_, fun b f hf => ?_⟩
  · refine separation_injective (m₀ := m₀) hcr hc (Eq.trans (eq_zero_of_tensorCoord fun s => ?_) (map_zero _).symm)
    have h3 : ∀ (b : ℕ) (s : SymIndex r b) (z : ((Σ b, SymIndex r b) →₀ K) ⊗[K] LineFree K n p),
        tensorCoord ⟨b, s⟩ z = tensorCoord s (π b z) := fun b s z => by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u f => rfl
    rw [h3]
    exact (congrArg (tensorCoord s.2) (hf s.1)).trans (map_zero _)
  · rw [LinearMap.comp_apply, h1, LinearMap.comp_apply]
    exact map_lineOp (hS b) x _
  · rw [LinearMap.comp_apply, h2, LinearMap.comp_apply]
    refine (map_modeEnergy (c := 0) (fun u => ?_) _).trans (by rw [Int.cast_zero, zero_smul, add_zero])
    ext s
    rw [Int.cast_zero, zero_smul, add_zero, sigmaProj_apply, wtOp_apply, wtOp_apply]
    rfl
  · refine map_mem_tensorIn _ (fun f hf => hf) (separation_mem hcr hP (fun x hx h => hPQ x hx ?_) hf)
    rw [blockVar_eq_none] at h
    by_cases h3 : x.2 = m₀
    · exact Or.inr ((hc0 _).mp (h h3))
    · exact Or.inl h3

/-- **The block of the letters `y_a₍ₘ₀₎`.** There are maps from the algebra `F` of the letters to `Sym^b(V) ⊗ F`,
`b = 0, 1, 2, …`, that separate these letters from the others, where `V` is the defining representation of `𝔤𝔩(M|L)`.
The letters of `P` have negative modes, and `Q` contains all letters of `P` except the letters `y_a₍ₘ₀₎`. If the letters
`y_a₍ₘ₀₎` have the weight `d`, then the monomials in `Sym^b(V)` have the weight `b d`. -/
theorem exists_isSeparation_y [Fintype I] {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hP : ∀ x ∈ P, x.2 < 0) {m₀ d : ℤ} (hd : ∀ a, δ (.inr (.inr a)) m₀ = d)
    (hPQ : ∀ x ∈ P, (∀ a, x ≠ (.inr (.inr a), m₀)) → x ∈ Q) :
    ∃ C : ∀ b, LineFree K n p →ₗ[K] (SymIndex p b →₀ K) ⊗[K] LineFree K n p,
      IsSeparation δ P Q (fun b => sym K p b) (fun b _ => b * d) C := by
  have hγ : Function.Injective fun a : I => (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) :=
    Sum.inr_injective.comp Sum.inr_injective
  refine (exists_isSeparation (K := K) (p := p) (r := p) hγ (fun _ => rfl) (T := symAll K p) rfl
    (S := fun b => sym K p b) (fun b => isHom_sigmaProj _ b) (symAll_op_one K p)
    (A := fun x a => if x.2 = a then Finsupp.single x.1 1 else 0) (fun x a u => ?_) (fun x a => ?_)
    (fun x a ha b hb => ?_) δ hP (m₀ := m₀) (Q := Q) fun x hx h => hPQ x hx fun a ha => ?_).imp fun C hC =>
      ⟨hC.eq_zero, hC.lineDer, fun b f => (hC.degOp b f).trans ?_, hC.mem⟩
  · rw [symAll_op_mulAll]
    refine congrArg₂ (· + ·) rfl ?_
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
    · rw [map_zero]
  · change (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)) = _
    split_ifs
    · rw [Finsupp.mapDomain_single]
    · rw [Finsupp.mapDomain_zero]
  · rintro ⟨b, rfl⟩
    rcases a with s | a | a
    · exact absurd hb (Finset.notMem_empty _)
    · change _ ∈ (if x.1 = a then _ • Finsupp.single (Sum.inr (Sum.inl x.2)) 1 else (0 : _ →₀ K)).support at hb
      split_ifs at hb
      · have h1 := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hb))
        exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact absurd hb (Finset.notMem_empty _)
    · exact ha ⟨a, rfl⟩
  · subst ha
    rcases h with h | h
    · exact h rfl
    · exact h ⟨a, rfl⟩
  · congr 2
    funext s
    rw [Finset.sum_congr rfl fun i _ => by rw [hd], ← Finset.sum_mul, ← Nat.cast_sum, s.2.2]

end Block

end W1Infinity.BRST
