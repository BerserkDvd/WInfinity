module

public import W1Infinity.Boxes.Annihilators.HeightFunction
public import W1Infinity.Boxes.Annihilators.Ideals
public import VertexAlgebraTools.Modules.Annihilators
public import W1Infinity.Yangian.HighestWeight.Divisors

import Mathlib.Tactic.LinearCombination
import W1Infinity.Boxes.Fock.BosonStep
import W1Infinity.Boxes.Fock.FockModules

/-!
# A lower bound for the number of bosons

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `P` be a module with a
highest weight vector, with the function `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level with `σ₃ψ = -h_b`,
and let the ideal of the box `b` act by zero on `P`. Choose a point in every class of `K` modulo the lattice
`ℤε₁ + ℤε₂`. For `x ∈ K` let `x̄` be the chosen point of the class of `x`, and let `a(x)` be the box with a coordinate
zero and `x + h_{a(x)} = x̄` (`Corners`). Let `|b| = b₁ + b₂ + b₃`.

* `corner_bound`: the multisets `{z̄ : z ∈ Z}` and `{q̄ : q ∈ Q}` agree, so every class contains as many zeros as poles.
  And `∑_{q ∈ Q} |a(q)| ≤ |b| + ∑_{z ∈ Z} |a(z)|`.
* `heightPairing_corner_le`: in other words `∑_{z ∈ Z} g(z) - ∑_{q ∈ Q} g(q) ≤ |b|` for the height functions
  `g(x) = m(x̄) - |a(x)|` (`Corners.isHeightFunction`).

*Proof.* For every `z ∈ Z` there is a module that is annihilated by the ideal of the box `a(z)` and that contributes the
factor `(u - z̄)/(u - z)` to the function of a tensor product (`exists_bosons`). Let `F` be the tensor product of these
modules. Then the ideal of the box `b + ∑ a(z)` annihilates `P ⊗ F`. Let `L` be the irreducible module with the
function `∏_{z ∈ Z} (u - z̄)/∏_{q ∈ Q} (u - q)`. It is a quotient of a submodule of `P ⊗ F`, so this ideal annihilates
`L` as well. Let `L₀` be the irreducible module with the function `∏_{z ∈ Z} (u - z̄)/∏_{q ∈ Q} (u - q̄)`.

1. *Moving the poles* (`annihilator_le_of_points`). Let `c` be a box such that the level `χ` of `L₀` is given by
   `σ₃χ = -h_c`, and such that the annihilator of `L₀` is contained in the ideal of `c` (`AnnihilatorLe`). Then the
   annihilator of `L` is contained in the ideal of `c + ∑ a(q)`. For the poles can be moved from `q̄` to `q` in steps
   from `x + εᵢ` to `x` with `a(x)ᵢ ≥ 1`. In every step the function is multiplied by `(u - x - εᵢ)/(u - x)`, the
   function of one boson of the kind `i`. By `annihilator_le_boxIdeal_add_single` this adds the unit vector `eᵢ` to the
   box, if the function before the step has no zero at the points `x + h_d` with `dᵢ = 0`. All zeros are chosen points.
   So a zero `x + h_d` would be the point `x̄`, and this implies `d ≥ a(x)`, because `a(x)` is the smallest box with
   `x + h_{a(x)} = x̄`. But `dᵢ = 0 < a(x)ᵢ`.
2. *If the two multisets of chosen points agree*, then `L₀` has the function `1`. The ideal of the box `0` is the
   largest proper ideal at the level zero, so it contains the annihilator of `L₀`. By step 1 the annihilator of `L` is
   contained in the ideal of `∑ a(q)`. It contains the ideal of `b + ∑ a(z)`, so `∑ a(q) ≤ b + ∑ a(z)`.
3. *If they do not agree*, there is a chosen point `w` that occurs more often among the `q̄` than among the `z̄`.
   Multiply the function of `L₀` successively by `(u - w)/(u - w + ε₁)`, `(u - w + ε₁)/(u - w + ε₁ + ε₂)` and
   `(u - w + ε₁ + ε₂)/(u - w)`, the functions of bosons of the kinds `1`, `2`, `3`. The product is `1`. Before every
   step the function has no zeros in the class of `w`, so `annihilator_le_boxIdeal_add_single` applies three times: if
   the annihilator of `L₀` is contained in the ideal of a box `c`, then it is contained in the ideal of `c + (1,1,1)`
   (`annihilator_le_add_one`). There is a box `c` to begin with. For the level `χ` of `L₀` is given by
   `σ₃χ = ∑ q̄ - ∑ z̄ = ∑ h_{a(q)} - ∑ h_{a(z)} - h_b`. This is a point of the lattice, so `σ₃χ = -h_c` for a box `c`
   with a coordinate zero, and the ideal of this box is the largest proper ideal. It follows that the annihilators of
   `L₀` and, by step 1, of `L` are contained in the ideals of arbitrarily large boxes. But the annihilator of `L`
   contains the ideal of `b + ∑ a(z)`, a contradiction.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf.RationalModules
open VertexModule (IsIrreducible annihilator)

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (a : Corners ε₁ ε₂)

/-! ### Two bounds for an annihilator -/

section Bounds

/-- **An upper bound for annihilators.** The annihilators of all irreducible modules with the function
`∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` are contained in the ideal of the box `c`, and the level `χ` of these modules is
given by `σ₃χ = -h_c`. -/
def AnnihilatorLe (c : Box) (Z Q : Multiset K) : Prop :=
  ∀ (χ : K) (P : PointedModule ε₁ ε₂ χ), IsIrreducible K (W1Inf K ε₁ ε₂ χ) P.carrier →
    HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q → sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ c = 0 ∧
      annihilator K (W1Inf K ε₁ ε₂ χ) P.carrier ≤ boxIdeal hε χ c

/-- **A lower bound for annihilators.** The ideal of the box `b` acts by zero on a module with a highest weight vector
and with the function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level `χ` with `σ₃χ = -h_b`. -/
private def LeAnnihilator (b : Box) (Z Q : Multiset K) : Prop :=
  ∃ (χ : K) (P : PointedModule ε₁ ε₂ χ), HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q ∧
    sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ b = 0 ∧ boxIdeal hε χ b ≤ annihilator K (W1Inf K ε₁ ε₂ χ) P.carrier

omit [Algebra ℚ K] in
/-- Let `σ₃ ≠ 0`. For every box `d` there is a level `χ` with `σ₃χ = -h_d`. -/
theorem exists_level_of_box (hσ : sigma₃ ε₁ ε₂ ≠ 0) (d : Box) : ∃ χ, sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ d = 0 :=
  ⟨-(boxWeight ε₁ ε₂ d / sigma₃ ε₁ ε₂), by rw [mul_neg, mul_div_cancel₀ _ hσ, neg_add_cancel]⟩

variable {hε} {b c : Box} {Z Q : Multiset K}

/-- The level of a module with the zeros `Z` and the poles `Q` is given by `σ₃ψ = ∑ Q - ∑ Z`. -/
private theorem mul_level_eq {P : PointedModule ε₁ ε₂ ψ} (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) :
    sigma₃ ε₁ ε₂ * ψ = Q.sum - Z.sum := by
  rw [← hd.mul_zero_eq, show P.psi 0 = ψ from highestPsi_zero _ _ _ _]

/-- If the ideal of the box `b` is a lower bound and the ideal of the box `c` is an upper bound, then the first ideal is
contained in the second one, and therefore `c ≤ b`. -/
private theorem LeAnnihilator.le (h : LeAnnihilator hε b Z Q) (h' : AnnihilatorLe hε c Z Q) : c ≤ b := by
  obtain ⟨χ, P, hd, -, hP⟩ := h
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the irreducible module `L` with the same function is a quotient of a submodule of `P`
  obtain ⟨L, hL, hdL⟩ := exists_pointedModule hσ hd.card_eq (mul_level_eq hd)
  have h1 : P.weights = L.weights := highestPsi_injective ε₁ ε₂ χ (hd.unique hσ hdL)
  have h2 := (h1 ▸ P.isHighestWeight).annihilator_le P.vector_ne_zero L.isHighestWeight L.vector_ne_zero hL
  exact (boxIdeal_le_iff hε).mp ((hP.trans h2).trans (h' χ L hL hdL).2)

/-- If a coordinate of the box `c` is zero and `∑ Z = ∑ Q + h_c`, then the ideal of `c` is an upper bound, because it is
the largest proper ideal at the level with `σ₃χ = -h_c`. -/
private theorem AnnihilatorLe.of_eq_zero (h0 : ∃ i, c i = 0) (hc : Q.sum + boxWeight ε₁ ε₂ c = Z.sum) :
    AnnihilatorLe hε c Z Q := fun χ P hP hd => by
  have h1 : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ c = 0 := by linear_combination mul_level_eq hd + hc
  have := hP.nontrivial
  exact ⟨h1, annihilator_le_boxIdeal_of_eq_zero hε h1 h0⟩

/-- Common zeros and poles cancel. -/
private theorem annihilatorLe_cons {x : K} : AnnihilatorLe hε c (x ::ₘ Z) (x ::ₘ Q) ↔ AnnihilatorLe hε c Z Q := by
  simp only [AnnihilatorLe, hasDivisor_cons]

/-- **The upper bound after adding one boson.** This is `annihilator_le_boxIdeal_add_single` for multisets of zeros and
poles. The function is multiplied by `(u - x - εᵢ)/(u - x)`. Before the multiplication it must not have zeros at the
points `x + h_f` with `fᵢ = 0`. -/
private theorem AnnihilatorLe.mul_single [DecidableEq K] (h : AnnihilatorLe hε c Z Q) {x : K} {i : Fin 3}
    (hx : ∀ f : Box, f i = 0 → Z.count (x + boxWeight ε₁ ε₂ f) ≤ Q.count (x + boxWeight ε₁ ε₂ f)) :
    AnnihilatorLe hε (c + Pi.single i 1) ((x + boxWeight ε₁ ε₂ (Pi.single i 1)) ::ₘ Z) (x ::ₘ Q) := fun χ' L hL hd => by
  have hσ := sigma₃_ne_zero_of_independent hε
  obtain ⟨χ, hχ⟩ := exists_level_of_box hσ (Pi.single i 1)
  obtain ⟨ψ, rfl⟩ : ∃ ψ, χ' = ψ + χ := ⟨χ' - χ, (sub_add_cancel _ _).symm⟩
  obtain ⟨P, hP, hdP⟩ := exists_pointedModule (ψ := ψ) (Z := Z) (Q := Q) hσ (by simpa using hd.card_eq) (by
    have h1 := mul_level_eq hd
    rw [Multiset.sum_cons, Multiset.sum_cons] at h1
    linear_combination h1 - hχ)
  obtain ⟨h1, h2⟩ := h ψ P hP hdP
  obtain ⟨l, hl, rfl, rfl⟩ := hdP.exists_list
  refine ⟨by rw [boxWeight_add]; linear_combination h1 + hχ, annihilator_le_boxIdeal_add_single hε (x := x) h1 hP hl
    h2 (by simpa only [Multiset.coe_count] using hx) hL ?_⟩
  simpa [HasZerosPoles, Function.comp_def, mul_comm, mul_left_comm] using hd.prod_eq

/-- **The upper bound after adding several bosons.** Let `d` be a box. The function is multiplied by
`(u - x - h_d)/(u - x)`. This is a product of the functions of `d₁`, `d₂`, `d₃` bosons of the three kinds that belong
to the steps of a path from `x` to `x + h_d`. Every point `x + h_f` for a box `f` that is not `≥ d` must occur in
`Z + {x + h_d}` at most as often as in `Q`. -/
private theorem AnnihilatorLe.mul [DecidableEq K] (h : AnnihilatorLe hε c Z Q) {x : K} {d : Box}
    (hx : ∀ f : Box, ¬d ≤ f →
      ((x + boxWeight ε₁ ε₂ d) ::ₘ Z).count (x + boxWeight ε₁ ε₂ f) ≤ Q.count (x + boxWeight ε₁ ε₂ f)) :
    AnnihilatorLe hε (c + d) ((x + boxWeight ε₁ ε₂ d) ::ₘ Z) (x ::ₘ Q) := by
  induction d using Box.induction_add_single generalizing x with
  | zero => simpa [boxWeight_zero, annihilatorLe_cons] using h
  | add_single d i ih =>
    have e : ∀ f : Box, x + boxWeight ε₁ ε₂ (Pi.single i 1) + boxWeight ε₁ ε₂ f =
      x + boxWeight ε₁ ε₂ (f + Pi.single i 1) := fun f => by rw [add_comm f, boxWeight_add, add_assoc]
    -- first the path from `x + εᵢ` to `x + εᵢ + h_d`, then the step from `x` to `x + εᵢ`
    have h1 := ih (x := x + boxWeight ε₁ ε₂ (Pi.single i 1)) fun f hf => by
      rw [e, e]
      exact hx _ (mt (add_le_add_iff_right _).mp hf)
    have h2 := h1.mul_single (x := x) (i := i) fun f hf => by
      rw [e]
      exact (hx f fun hle => by simpa [hf] using hle i).trans (Multiset.count_le_count_cons _ _ _)
    rwa [Multiset.cons_swap x, annihilatorLe_cons, e, add_assoc] at h2

/-- **The lower bound after adding several bosons.** The function is multiplied by `(u - x - h_d)/(u - x)`. The module
is the tensor product with the space of `d₁`, `d₂`, `d₃` bosons of the three kinds, with the vacuum at the position
`x`. -/
private theorem LeAnnihilator.mul (h : LeAnnihilator hε b Z Q) (x : K) (d : Box) :
    LeAnnihilator hε (b + d) ((x + boxWeight ε₁ ε₂ d) ::ₘ Z) (x ::ₘ Q) := by
  obtain ⟨ψ, P, hd, hb, hP⟩ := h
  obtain ⟨χ, hχ⟩ := exists_level_of_box (sigma₃_ne_zero_of_independent hε) d
  obtain ⟨F, h1, h2⟩ := exists_bosons hε hχ
  -- in `ψ_P(u) ψ_F(u + σ₃ψ)` the position of the second factor is moved by `-σ₃ψ`
  refine ⟨ψ + χ, P.tensor (F.shift (x + sigma₃ ε₁ ε₂ * ψ)), ?_, by rw [boxWeight_add]; linear_combination hb + hχ,
    PointedModule.boxIdeal_le_annihilator_tensor hε hb hχ hP (h2.trans (F.annihilator_le_shift _))⟩
  have h3 :
      HasDivisor (sigma₃ ε₁ ε₂)
        (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (F.shift (x + sigma₃ ε₁ ε₂ * ψ)).psi)
      {x + boxWeight ε₁ ε₂ d} {x} := by
    rw [PointedModule.psi_shift, h1]
    convert ((hasZerosPoles_ite (sigma₃ ε₁ ε₂) χ).hasDivisor.shiftSeq (x + sigma₃ ε₁ ε₂ * ψ)).shiftSeq
      (-(sigma₃ ε₁ ε₂ * ψ)) using 1
    · simp only [List.map_singleton, Multiset.coe_singleton, Multiset.map_singleton, Multiset.singleton_inj]
      linear_combination hχ
    · simp
  rw [PointedModule.psi_tensor, ← Multiset.singleton_add, ← Multiset.singleton_add, add_comm _ Z, add_comm _ Q]
  exact hd.mulSeq h3

end Bounds

/-! ### Moving the poles and the zeros to the chosen points -/

omit [Algebra ℚ K] in
variable {a} in
/-- The points `x̄` for `x ∈ S` are chosen points. -/
private theorem point_eq_of_mem_map {S : Multiset K} {y : K} (hy : y ∈ S.map a.point) : a.point y = y := by
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hy
  exact a.point_point x

variable {hε} in
/-- **Moving the zeros to the chosen points.** If the ideal of the box `b` acts by zero on a module with the zeros `Z`
and the poles `Q`, then the ideal of the box `b + ∑_{z ∈ Z} a(z)` acts by zero on a module with the zeros `z̄` for
`z ∈ Z` and the poles `Q`. -/
private theorem LeAnnihilator.map_point {b : Box} {Z Q : Multiset K} (h : LeAnnihilator hε b Z Q) :
    LeAnnihilator hε (b + (Z.map a.box).sum) (Z.map a.point) Q := by
  -- multiply the function by `(u - z̄)/(u - z)` for all elements `z` of `S`
  have key : ∀ S : Multiset K, LeAnnihilator hε (b + (S.map a.box).sum) (S.map a.point + Z) (S + Q) := fun S => by
    induction S using Multiset.induction with
    | empty => simpa using h
    | cons z S ih => simpa [Corners.point, add_comm, add_left_comm, add_assoc] using ih.mul z (a.box z)
  obtain ⟨χ, F, hF, hF'⟩ := key Z
  exact ⟨χ, F, hasDivisor_add_right.mp (add_comm Z Q ▸ hF), hF'⟩

/-- **Moving the poles away from the chosen points.** Let `Z` consist of chosen points. If the ideal of the box `c` is
an upper bound (`AnnihilatorLe`) for the annihilators of the irreducible modules with the function
`∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q̄)`, then the ideal of the box `c + ∑_{q ∈ Q} a(q)` is an upper bound for the
annihilators of the irreducible modules with the function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. -/
theorem annihilator_le_of_points {Z Q : Multiset K} (hZ : ∀ z ∈ Z, a.point z = z) {c : Box}
    (h : AnnihilatorLe hε c Z (Q.map a.point)) : AnnihilatorLe hε (c + (Q.map a.box).sum) Z Q := by
  classical
  -- multiply the function by `(u - q̄)/(u - q)` for all elements `q` of `S`
  have key : ∀ S : Multiset K, AnnihilatorLe hε (c + (S.map a.box).sum) (S.map a.point + Z) (S + Q.map a.point) := by
    intro S
    induction S using Multiset.induction with
    | empty => simpa using h
    | cons q S ih =>
      have h1 := ih.mul (x := q) (d := a.box q) fun f hf => by
        -- a zero `q + h_f` is a chosen point, and therefore `f ≥ a(q)`
        rw [← Corners.point, ← Multiset.cons_add, ← Multiset.map_cons, Multiset.count_eq_zero_of_notMem fun hq => ?_]
        · exact Nat.zero_le _
        · have h2 := (Multiset.mem_add.mp hq).elim point_eq_of_mem_map (hZ _)
          obtain ⟨n, rfl⟩ := a.exists_eq_box_add hε (h2.symm.trans (a.point_add_boxWeight q f))
          exact hf le_self_add
      simpa [Corners.point, add_comm, add_left_comm, add_assoc] using h1
  exact fun χ L hL hd => key Q χ L hL (add_comm Z _ ▸ hasDivisor_add_right.mpr hd)

/-- **More poles than zeros at a chosen point.** Let `Z` consist of chosen points, and let the chosen point `w` occur
more often in `Q` than in `Z`. If the ideal of the box `c` is an upper bound (`AnnihilatorLe`) for the annihilators of
the irreducible modules with the function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, then the ideal of the box
`c + (1,1,1)` is one as well. -/
theorem annihilator_le_add_one [DecidableEq K] {Z Q : Multiset K} (hZ : ∀ z ∈ Z, a.point z = z) {w : K}
    (hw : a.point w = w) (hlt : Z.count w < Q.count w) {c : Box} (h : AnnihilatorLe hε c Z Q) :
    AnnihilatorLe hε (c + 1) Z Q := by
  have h0 : boxWeight ε₁ ε₂ 1 = 0 := boxWeight_const ε₁ ε₂ 1
  -- the bosons on a path from `w` to `w + h_{(1,1,1)} = w`
  have h1 := h.mul (x := w) (d := 1) fun f _ => by
    rw [h0, add_zero]
    obtain hf | hf := eq_or_ne (w + boxWeight ε₁ ε₂ f) w
    · rw [hf, Multiset.count_cons_self]
      exact hlt
    · -- a zero in the class of `w` is a chosen point, so it is `w`
      rw [Multiset.count_cons_of_ne hf, Multiset.count_eq_zero_of_notMem fun hz => hf ?_]
      · exact Nat.zero_le _
      · rw [← hZ _ hz, a.point_add_boxWeight, hw]
  rwa [h0, add_zero, annihilatorLe_cons] at h1

/-! ### The bound -/

omit [Algebra ℚ K] in
/-- `∑ x̄ = ∑ x + h_d` for `d = ∑ a(x)`. -/
private theorem sum_map_point (S : Multiset K) :
    (S.map a.point).sum = S.sum + boxWeight ε₁ ε₂ (S.map a.box).sum :=
  (sum_map_add_boxWeight ε₁ ε₂ S id a.box).trans (by rw [Multiset.map_id])

/-- **The bound.** Let the ideal of the box `b` act by zero on a module with a highest weight vector and with the
function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level with `σ₃ψ = -h_b`. Then every class of `K` modulo the
lattice contains as many zeros as poles, and `∑_{q ∈ Q} |a(q)| ≤ |b| + ∑_{z ∈ Z} |a(z)|`. -/
theorem corner_bound {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) {P : PointedModule ε₁ ε₂ ψ}
    (hP : boxIdeal hε ψ b ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) : Z.map a.point = Q.map a.point ∧
      (Q.map fun q => ∑ i, a.box q i).sum ≤ ∑ i, b i + (Z.map fun z => ∑ i, a.box z i).sum := by
  classical
  have h1 : LeAnnihilator hε (b + (Z.map a.box).sum) (Z.map a.point) Q := .map_point a ⟨ψ, P, hd, hb, hP⟩
  -- by step 1 an upper bound for `L₀` gives an upper bound for `L`
  have h2 : ∀ c : Box, AnnihilatorLe hε c (Z.map a.point) (Q.map a.point) →
      c + (Q.map a.box).sum ≤ b + (Z.map a.box).sum := fun c hc =>
    h1.le (annihilator_le_of_points hε a (fun _ => point_eq_of_mem_map) hc)
  have h3 : Z.map a.point = Q.map a.point := by
    by_contra hne
    obtain ⟨w, hw⟩ : ∃ w, (Z.map a.point).count w < (Q.map a.point).count w := by
      by_contra! h
      exact hne (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr h) (by simp [hd.card_eq])).symm
    have hw' : a.point w = w := point_eq_of_mem_map (Multiset.count_pos.mp (Nat.zero_lt_of_lt hw))
    -- the box `c` with a coordinate zero at the level of `L₀`
    obtain ⟨c, hc0, hc⟩ := exists_boxWeight_eq_sub ε₁ ε₂ (b + (Z.map a.box).sum) (Q.map a.box).sum
    have h4 : ∀ k : ℕ, AnnihilatorLe hε (c + k • 1) (Z.map a.point) (Q.map a.point) := fun k => by
      induction k with
      | zero =>
        rw [zero_smul, add_zero]
        refine .of_eq_zero hc0 ?_
        rw [sum_map_point, sum_map_point, hc, boxWeight_add]
        linear_combination hb - mul_level_eq hd
      | succ k ih =>
        rw [succ_nsmul, ← add_assoc]
        exact annihilator_le_add_one hε a (fun _ => point_eq_of_mem_map) hw' hw ih
    have h5 := h2 _ (h4 (b 0 + (Z.map a.box).sum 0 + 1)) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h5
    omega
  refine ⟨h3, ?_⟩
  -- the function of `L₀` is `1`
  have h4 := h2 0 (.of_eq_zero ⟨0, rfl⟩ (by rw [h3, boxWeight_zero, add_zero]))
  have h5 : ∀ S : Multiset K, (S.map fun x => ∑ i, a.box x i).sum = ∑ i, (S.map a.box).sum i := fun S => by
    simp only [Pi.multiset_sum_apply, Multiset.map_map]
    exact Multiset.sum_map_sum_map _ _
  rw [h5, h5, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h4 i

/-- **The bound for the height functions with corners at the chosen points**: under the assumptions of `corner_bound`
`∑_{z ∈ Z} g(z) - ∑_{q ∈ Q} g(q) ≤ |b|` for `g(x) = m(x̄) - |a(x)|` and every function `m : K → ℤ`. -/
theorem heightPairing_corner_le {b : Box} (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) {P : PointedModule ε₁ ε₂ ψ}
    (hP : boxIdeal hε ψ b ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) (m : K → ℤ) :
    heightPairing (fun x => m (a.point x) - (∑ i, a.box x i : ℕ)) Z Q ≤ (∑ i, b i : ℕ) := by
  obtain ⟨h1, h2⟩ := corner_bound hε a hb hP hd
  have h3 : ∀ S : Multiset K, (S.map fun x => m (a.point x) - ((∑ i, a.box x i : ℕ) : ℤ)).sum =
      ((S.map a.point).map m).sum - ((S.map fun x => ∑ i, a.box x i).sum : ℕ) := fun S => by
    simp [Multiset.sum_map_sub]
  rw [heightPairing, h3, h3, h1]
  omega

end W1Infinity.W1Inf
