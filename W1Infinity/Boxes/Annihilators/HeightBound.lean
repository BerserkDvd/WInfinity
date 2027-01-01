module

public import W1Infinity.Boxes.Annihilators.HeightFunction
public import W1Infinity.Boxes.Annihilators.Ideals
public import VertexAlgebraTools.Modules.Annihilators
public import W1Infinity.Yangian.HighestWeight.Divisors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Model.AddBox
import W1Infinity.Boxes.Corners.CornerBound

/-!
# Height functions and the ideals that annihilate a module

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `P` be an irreducible
module with a highest weight vector and with the function `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level
with `σ₃ψ = -h_b`. Let `|b| = b₁ + b₂ + b₃`.

* `heightPairing_le_of_boxIdeal_le`: if the ideal of the box `b` annihilates `P`, then
  `⟨f, Z - Q⟩ = ∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ |b|` for every height function `f`.

By `exists_bosons_of_heightPairing_le` in `W1Infinity.Boxes.Recognition.Matching` this implies that `ψ(u)` is a function
of `b₁`, `b₂`, `b₃` bosons.

*Proof.* Let `f` be a height function. Choose a point in every class of `K` modulo the lattice `ℤε₁ + ℤε₂`. Let `x̄` be
the chosen point of the class of `x`, and let `a(x)` be the box with a coordinate zero and `x + h_{a(x)} = x̄`
(`Corners`). Let `M` be an upper bound for the numbers `f(x) + |a(x)|` with `x ∈ Z` or `x ∈ Q`, let `m(x)` be the number
among `M`, `M + 1`, `M + 2` with `m(x) ≡ f(x)` modulo three, and let `g(x) = m(x̄) - |a(x)|`. This is a height function
(`Corners.isHeightFunction`). One has `g ≡ f` modulo three, because `f(x̄) ≡ f(x) + |a(x)|`. Moreover `f ≤ g` on `Z` and
`Q`, and `g ≤ m₀` for `m₀ = M + 2`. For `g` the statement is `heightPairing_corner_le`. We fix `g` and show the
statement for all `P`, `b` and all height functions `f` with `f ≡ g` modulo three and `f ≤ g` on `Z` and `Q`, by
induction on the number

    μ = ∑_{q ∈ Q} 4^{m₀ - f(q)}.

The exponents are not negative, because `f(q) ≤ g(q) ≤ m₀`.

1. If `f(q) = g(q)` for all `q ∈ Q`, then `⟨f, Z - Q⟩ ≤ ⟨g, Z - Q⟩ ≤ |b|`.
2. Otherwise let `x ∈ Q` be an element with `f(x) < g(x)` and with the smallest value `f(x)`. If `x` belongs to `Z` as
   well, then it can be cancelled in `Z` and in `Q`. The function `ψ(u)` and the number `⟨f, Z - Q⟩` do not change, and
   `μ` decreases. So let `x ∉ Z`.
3. For every `y` let `f'(y)` be the minimum of `g(y)` and of all numbers `f(q) + |d|` with `q ∈ Q` and `y = q + h_d`.
   This is the largest height function with `f' ≤ g` and with `f' ≤ f` on `Q` (`IsHeightFunction.exists_lower`), and
   `f' ≥ f` at all points with `f ≤ g`. So `f' = f` on `Q` and `f' ≥ f` on `Z`, and `⟨f, Z - Q⟩ ≤ ⟨f', Z - Q⟩`.
   *The function* `f'` *has a local minimum at* `x` (`IsHeightFunction.exists_localMin`): `f'(x - εᵢ) = f(x) + 2` for
   `i = 1, 2, 3`. Otherwise `f'(x - εᵢ) = f(x) - 1`. This is smaller than `g(x) - 1 ≤ g(x - εᵢ)`, so it is `f(q) + |d|`
   with `x - εᵢ = q + h_d` and `q ∈ Q`. But then `f(q) < f(x)` and
   `g(q) ≥ g(x - εᵢ) - |d| ≥ g(x) - 1 - |d| > f(q)`, which contradicts the choice of `x`. It follows that
   `f'(x + εⱼ) = f(x) + 1` for all `j`, because `x + εⱼ + εₖ = x - εᵢ` for `{i, j, k} = {1, 2, 3}`.
4. Now `boxIdeal_le_annihilator_add_box` applies: the ideal of the box `b + e₁` annihilates the irreducible module with
   the zeros `Z' = Z + {x - ε₂, x - ε₃}` and the poles `Q' = Q - {x} + {x + ε₁, x + ε₂, x + ε₃}`. One has
   `⟨f', Z' - Q'⟩ = ⟨f', Z - Q⟩ + 2(f(x) + 2) + f(x) - 3(f(x) + 1) = ⟨f', Z - Q⟩ + 1`. In `μ` one term `4^k` with
   `k ≥ 1` is replaced by three terms `4^{k-1}`. So by induction `⟨f', Z - Q⟩ + 1 ≤ |b| + 1`.

The induction uses only three properties of the relation "the ideal of `b` annihilates an irreducible module with the
zeros `Z` and the poles `Q`": the cancellation in step 2, the statement on modules in step 4, and the inequality for
`g`. In `heightPairing_le_of_step` it is carried out for an arbitrary relation with these properties.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

/-! ### The induction -/

section Induction

variable {K : Type*} [Field K] {ε₁ ε₂ : K}

/-- **A height function with a local minimum.** Let `f ≡ g` modulo three be height functions with `f ≤ g` on a finite
multiset `Q`, and let `f(q) < g(q)` for some `q ∈ Q`. Then there are a point `x ∈ Q` with `f(x) < g(x)` and a height
function `f' ≤ g` with `f' ≡ g` modulo three, `f' = f` on `Q`, and `f' ≥ f` at all points with `f ≤ g`, such that
`f'(x - εᵢ) = f(x) + 2` and `f'(x + εᵢ) = f(x) + 1` for `i = 1, 2, 3`. -/
theorem IsHeightFunction.exists_localMin {f g : K → ℤ} (hf : IsHeightFunction ε₁ ε₂ f) (hg : IsHeightFunction ε₁ ε₂ g)
    (hfg : ∀ y, f y ≡ g y [ZMOD 3]) {Q : Multiset K} (hQ : ∀ q ∈ Q, f q ≤ g q) (hlt : ∃ q ∈ Q, f q < g q) :
    ∃ x ∈ Q, f x < g x ∧ ∃ f', IsHeightFunction ε₁ ε₂ f' ∧ (∀ y, f' y ≤ g y) ∧ (∀ y, f' y ≡ g y [ZMOD 3]) ∧
      (∀ q ∈ Q, f' q = f q) ∧ (∀ y, f y ≤ g y → f y ≤ f' y) ∧
        ∀ i, f' (x - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) = f x + 2 ∧ f' (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) = f x + 1 := by
  classical
  -- a point `x` of `Q` with `f(x) < g(x)` and with the smallest value `f(x)`
  obtain ⟨x, hx, hmin⟩ := (Q.toFinset.filter fun q => f q < g q).exists_min_image f
    (hlt.imp fun q hq => by simpa using hq)
  -- lower `g` to the values of `f` on `Q`
  obtain ⟨f', hf', h1, h2, h3, h4, h5⟩ := hg.exists_lower Q.toFinset (r := f) fun q _ => hfg q
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx hmin h3 h4
  replace h5 := h5 f hf fun _ _ => le_rfl
  have h6 : ∀ q ∈ Q, f' q = f q := fun q hq => (h3 q hq).antisymm (h5 q (hQ q hq))
  have h7 : ∀ i, f' (x - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) = f x + 2 := fun i => by
    have a1 := hf' (x - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) i
    have a2 := hg (x - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) i
    rw [sub_add_cancel] at a1 a2
    rw [h6 x hx.1] at a1
    rcases h4 (x - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) with h | ⟨q, hq, d, hd, h⟩
    · omega
    · -- if `f'(x - εᵢ) = f(x) - 1`, then `f(q) < f(x)` and `f(q) < g(q)`
      have a3 := hg.apply_add_boxWeight_le q d
      have a4 := fun h => hmin q ⟨hq, h⟩
      rw [← hd] at a3
      omega
  refine ⟨x, hx.1, hx.2, f', hf', h1, h2, h6, h5, fun i => ⟨h7 i, ?_⟩⟩
  have h8 : x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1) = x - ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 2) := by
    fin_cases i <;> simp [eps₃] <;> ring
  have a1 := hf' x i
  have a2 := hf' (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) (i + 1)
  rw [h8, h7] at a2
  rw [h6 x hx.1] at a1
  omega

/-- **The induction.** Let `g` be a height function that is bounded from above, and let `A(b, Z, Q)` be a relation
between a box `b` and two finite multisets `Z` and `Q` of elements of `K` with the following properties.

* If `A(b, Z + {x}, Q + {x})`, then `A(b, Z, Q)`.
* If `A(b, Z, Q + {x})` and `x ∉ Z`, then `A(b + e₁, Z + {x - ε₂, x - ε₃}, Q + {x + ε₁, x + ε₂, x + ε₃})`.
* If `A(b, Z, Q)`, then `∑_{z ∈ Z} g(z) - ∑_{q ∈ Q} g(q) ≤ |b|`.

Then `A(b, Z, Q)` implies `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ |b|` for all height functions `f ≡ g` modulo three with
`f ≤ g` on `Z` and `Q`. -/
theorem heightPairing_le_of_step {A : Box → Multiset K → Multiset K → Prop}
    (hcancel : ∀ b Z Q x, A b (x ::ₘ Z) (x ::ₘ Q) → A b Z Q)
    (hstep : ∀ b Z Q x, A b Z (x ::ₘ Q) → x ∉ Z →
      A (b + Pi.single 0 1) (Z + {x - ε₂, x - eps₃ ε₁ ε₂}) (Q + {x + ε₁, x + ε₂, x + eps₃ ε₁ ε₂}))
    {g : K → ℤ} (hg : IsHeightFunction ε₁ ε₂ g) {m₀ : ℤ} (hm : ∀ x, g x ≤ m₀)
    (hA : ∀ b Z Q, A b Z Q → heightPairing g Z Q ≤ (∑ i, b i : ℕ)) {b : Box} {Z Q : Multiset K} (h : A b Z Q)
    {f : K → ℤ} (hf : IsHeightFunction ε₁ ε₂ f) (hfg : ∀ x, f x ≡ g x [ZMOD 3]) (hZ : ∀ z ∈ Z, f z ≤ g z)
    (hQ : ∀ q ∈ Q, f q ≤ g q) : heightPairing f Z Q ≤ (∑ i, b i : ℕ) := by
  induction hn : ((Q.map f).map fun t => 4 ^ (m₀ - t).toNat).sum using Nat.strong_induction_on generalizing b Z Q f with
  | _ n ih =>
    by_cases h0 : ∀ q ∈ Q, g q ≤ f q
    · -- `f = g` on `Q`, and `f ≤ g` on `Z`
      exact (sub_le_sub (Multiset.sum_map_le_sum_map _ _ hZ) (Multiset.sum_map_le_sum_map _ _ h0)).trans (hA b Z Q h)
    push Not at h0
    obtain ⟨x, hxQ, hxg, f', hf', h1, h2, h3, h4, h5⟩ := hf.exists_localMin hg hfg hQ h0
    obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hxQ
    -- the term of `x` in the sum is `4 ^ (k + 1)`
    obtain ⟨k, hk, hk'⟩ : ∃ k, (m₀ - f x).toNat = k + 1 ∧ (m₀ - (f x + 1)).toNat = k :=
      ⟨_, by have := hm x; omega, rfl⟩
    have hk0 : 0 < 4 ^ k := Nat.pow_pos (by norm_num)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, hk, pow_succ] at hn
    by_cases hxZ : x ∈ Z
    · -- cancel `x`
      obtain ⟨Z, rfl⟩ := Multiset.exists_cons_of_mem hxZ
      rw [heightPairing_cons_cons]
      exact ih _ (by omega) (hcancel b Z Q x h) hf hfg (fun z hz => hZ z (Multiset.mem_cons_of_mem hz))
        (fun q hq => hQ q (Multiset.mem_cons_of_mem hq)) rfl
    -- the values of `f'` on the multisets `Z'` and `Q'` of the next step
    have e1 : (Z + {x - ε₂, x - eps₃ ε₁ ε₂}).map f' = Z.map f' + {f x + 2, f x + 2} := by
      have a1 : f' (x - ε₂) = f x + 2 := (h5 1).1
      have a2 : f' (x - eps₃ ε₁ ε₂) = f x + 2 := (h5 2).1
      simp [a1, a2]
    have e2 : (Q + {x + ε₁, x + ε₂, x + eps₃ ε₁ ε₂}).map f' = Q.map f + {f x + 1, f x + 1, f x + 1} := by
      have a0 : f' (x + ε₁) = f x + 1 := (h5 0).2
      have a1 : f' (x + ε₂) = f x + 1 := (h5 1).2
      have a2 : f' (x + eps₃ ε₁ ε₂) = f x + 1 := (h5 2).2
      have a3 : Q.map f' = Q.map f := Multiset.map_congr rfl fun q hq => h3 q (Multiset.mem_cons_of_mem hq)
      simp [a0, a1, a2, a3]
    have h6 := ih _ ?_ (hstep b Z Q x h hxZ) hf' h2 (fun z _ => h1 z) (fun q _ => h1 q) rfl
    · -- `⟨f', Z' - Q'⟩ = ⟨f', Z - Q⟩ + 1`
      have h7 : (Z.map f).sum ≤ (Z.map f').sum := Multiset.sum_map_le_sum_map _ _ fun z hz => h4 z (hZ z hz)
      rw [heightPairing, e1, e2, Box.sum_add_single, Nat.cast_succ] at h6
      simp only [heightPairing, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons,
        Multiset.sum_singleton] at h6 ⊢
      omega
    · -- `3 * 4 ^ k < 4 ^ (k + 1)`
      rw [e2]
      simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_add,
        Multiset.sum_cons, Multiset.sum_singleton, hk']
      omega

end Induction

/-! ### The bound -/

namespace W1Inf

open VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf.RationalModules
open VertexModule (IsIrreducible annihilator)

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-- **The bound for all height functions.** Let `P` be an irreducible module with a highest weight vector and with the
function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level with `σ₃ψ = -h_b`, and let the ideal of the box `b` act by
zero on `P`. Then `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ b₁ + b₂ + b₃` for every height function `f`. -/
theorem heightPairing_le_of_boxIdeal_le {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
    {P : PointedModule ε₁ ε₂ ψ} (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier)
    (hPb : boxIdeal hε ψ b ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) {f : K → ℤ} (hf : IsHeightFunction ε₁ ε₂ f) :
    heightPairing f Z Q ≤ (∑ i, b i : ℕ) := by
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the height function `g(x) = m(x̄) - |a(x)|`, where `M ≤ m ≤ M + 2`, and `f(x) + |a(x)| ≤ M` on `Z` and `Q`
  obtain ⟨a⟩ : Nonempty (Corners ε₁ ε₂) := inferInstance
  obtain ⟨M, hM⟩ := ((Z + Q).map fun x => f x + (∑ i, a.box x i : ℕ)).toFinset.exists_le
  let m : K → ℤ := fun x => M + (f x - M) % 3
  have hfg : ∀ x, f x ≡ m (a.point x) - (∑ i, a.box x i : ℕ) [ZMOD 3] := fun x => by
    have h : f (a.point x) ≡ _ [ZMOD 3] := hf.apply_add_boxWeight_modEq x (a.box x)
    simp only [Int.ModEq, m] at h ⊢
    omega
  have hle : ∀ x ∈ Z + Q, f x ≤ m (a.point x) - (∑ i, a.box x i : ℕ) := fun x hx => by
    have := hM _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx))
    simp only [m]
    omega
  refine heightPairing_le_of_step (A := fun b Z Q => ∃ (ψ : K) (P : PointedModule ε₁ ε₂ ψ),
    sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 ∧ IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier ∧
      boxIdeal hε ψ b ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier ∧ HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q)
    ?_ ?_ (a.isHeightFunction hε m) (m₀ := M + 2) (fun x => ?_) ?_ ⟨ψ, P, hb, hP, hPb, hd⟩ hf hfg
      (fun z hz => hle z (Multiset.mem_add.mpr (.inl hz))) fun q hq => hle q (Multiset.mem_add.mpr (.inr hq))
  · -- common zeros and poles cancel
    rintro b Z Q x ⟨ψ, P, hb, hP, hPb, hd⟩
    exact ⟨ψ, P, hb, hP, hPb, hasDivisor_cons.mp hd⟩
  · -- adding a box and a boson of the first kind, which has the level `χ`
    rintro b Z Q x ⟨ψ, P, hb, hP, hPb, hd⟩ hx
    obtain ⟨χ, hχ⟩ := exists_level_of_box hσ (Pi.single 0 1)
    have h1 : sigma₃ ε₁ ε₂ * ψ = x + Q.sum - Z.sum := by
      rw [← Multiset.sum_cons, ← hd.mul_zero_eq, PointedModule.psi, highestPsi_zero]
    have h2 : sigma₃ ε₁ ε₂ * χ + ε₁ = 0 := by simpa [boxWeight_single] using hχ
    obtain ⟨L, hL, hdL⟩ := exists_pointedModule (ψ := ψ + χ) hσ (Z := Z + {x - ε₂, x - eps₃ ε₁ ε₂})
      (Q := Q + {x + ε₁, x + ε₂, x + eps₃ ε₁ ε₂}) (by simp [hd.card_eq]) (by
        simp only [Multiset.insert_eq_cons, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton, eps₃]
        linear_combination h1 + h2)
    exact ⟨ψ + χ, L, by rw [boxWeight_add]; linear_combination hb + hχ, hL,
      boxIdeal_le_annihilator_add_box hε hb hχ hP hPb hd hx hL hdL, hdL⟩
  · -- `g ≤ M + 2`
    simp only [m]
    omega
  · -- the bound for `g`
    rintro b Z Q ⟨ψ, P, hb, -, hPb, hd⟩
    exact heightPairing_corner_le hε a hb hPb hd m

end W1Inf

end W1Infinity
