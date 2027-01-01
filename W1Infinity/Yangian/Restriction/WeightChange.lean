module

public import W1Infinity.Yangian.Shifted.Diagonal

/-!
# From diagonal weights to the Cartan sequence

Order the original M2 letters by decreasing charge. Once these ordered words
span, the highest-vector condition in M2 implies the chart condition at any
level. Equal diagonal weights give equal Cartan weights.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools VertexAlgebraTools.OrderedWeights AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {s p : K} {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Twice the charge of an M2 generator. -/
def m2Degree (i : ℕ × ℕ) : ℤ := 2 * ((i.1 : ℤ) - i.2)

/-- Order by decreasing charge, breaking ties by the first index. -/
def chargeOrder (i j : ℕ × ℕ) : Prop :=
  m2Degree j < m2Degree i ∨ m2Degree i = m2Degree j ∧ i.1 ≤ j.1

instance : Std.Total chargeOrder := ⟨by intros; unfold chargeOrder; omega⟩
instance : Std.Antisymm chargeOrder := ⟨by
  intro i j h k
  unfold chargeOrder m2Degree at h k
  exact Prod.ext (by omega) (by omega)⟩
instance : IsTrans _ chargeOrder := ⟨by
  intro i j k h l
  unfold chargeOrder at *
  omega⟩

variable [Algebra ℚ K] in
/-- The spanning hypothesis in the intrinsic presentation. -/
def ChargeSpan (s p : K) : Prop :=
  Submodule.span K (Set.range (m2Word (r := chargeOrder) s p)) = ⊤

variable [Algebra ℚ K] (hi : Function.Bijective (centralEvaluation s p)) (z : K)
  {π : M2 s p →ₐ[K] Module.End K M} {τ : M2 s p →ₐ[K] Module.End K N}
  {c : ℕ → K} {v : M} {v' : N}

local notation "A" => M2 s p
local notation "D" => atLevel hi z (cartan s p 2)
private abbrev gen (s p : K) (i : ℕ × ℕ) := M2.t s p i.1 i.2
local notation "t" => gen s p

private theorem order_span (hs : ChargeSpan s p) (x : A) :
    x ∈ Submodule.span K (words (t) m2Degree) := by
  have h : Submodule.span K (Set.range (m2Word (r := chargeOrder) s p)) ≤
      Submodule.span K (words (t) m2Degree) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, i.property.imp fun a => by unfold chargeOrder at a; omega, rfl⟩
  rw [show Submodule.span K (Set.range (m2Word (r := chargeOrder) s p)) = ⊤ from hs] at h
  exact h Submodule.mem_top

private theorem t_degree (i : ℕ × ℕ) :
    D * (t) i - (t) i * (D) = (m2Degree i : K) • (t) i := by
  have h := congrArg (atLevel hi z) (intoShifted_degree s p i.1 i.2)
  rw [map_sub, map_mul, map_mul, map_smul, atLevel_intoShifted] at h
  unfold m2Degree
  push_cast
  exact h

/-- At nonpositive charge all homogeneous operators act by common scalars. -/
theorem DiagonalHighest.homogeneous (h : DiagonalHighest π c v) (k : DiagonalHighest τ c v')
    (hs : ChargeSpan s p) (x : A) (n : ℤ) (hn : n ≤ 0) (he : D * x - x * (D) = (n : K) • x) :
    common π τ v v' n x := by
  refine common_of_degree (t) m2Degree ?_ (t_degree hi z) (order_span hs x) hn he
  rintro ⟨a, b⟩ hab
  simp only [m2Degree] at hab ⊢
  rcases (show a ≤ b by omega).eq_or_lt with e | e
  · subst b
    exact ⟨c a, by omega, h.weight a, k.weight a⟩
  · exact ⟨0, fun _ => rfl, by rw [zero_smul, h.kill a b e], by rw [zero_smul, k.kill a b e]⟩

/-- Equal diagonal weights imply equal values on the Cartan generators at every level. -/
theorem DiagonalHighest.common_cartan (h : DiagonalHighest π c v) (k : DiagonalHighest τ c v')
    (hs : ChargeSpan s p) (j : ℕ) :
    ∃ a : K, π (atLevel hi z (cartan s p j)) v = a • v ∧ τ (atLevel hi z (cartan s p j)) v' = a • v' := by
  have h0 : cartan s p 2 * cartan s p j - cartan s p j * cartan s p 2 = 0 :=
    Subtype.ext ((relations s p).psipsi 2 j)
  have he := congrArg (atLevel hi z) h0
  rw [map_sub, map_mul, map_mul, map_zero] at he
  obtain ⟨a, _, hv, hw⟩ := h.homogeneous hi z k hs (atLevel hi z (cartan s p j)) 0 le_rfl
    (by rw [he, Int.cast_zero, zero_smul])
  exact ⟨a, hv, hw⟩

/-- Intrinsic highest vectors are chart highest vectors at every level. -/
theorem DiagonalHighest.highest (h : DiagonalHighest π c v) (hs : ChargeSpan s p) :
    ∃ w, M2Highest hi z π w v := by
  choose w hw _ using fun j => h.common_cartan hi z h hs (j+1)
  refine ⟨w, h.ne, ?_, ?_, ?_⟩
  · intro j
    have h0 : cartan s p 2 * down s p j - down s p j * cartan s p 2 = -((2 : K) • down s p j) :=
      Subtype.ext ((relations s p).psi2_f j)
    have he := congrArg (atLevel hi z) h0
    rw [map_sub, map_mul, map_mul, map_neg, map_smul] at he
    obtain ⟨a, ha, hv, _⟩ := h.homogeneous hi z h hs (atLevel hi z (down s p j)) (-2) (by decide)
      (by rw [he, Int.cast_neg, Int.cast_ofNat, neg_smul])
    rw [AlgHom.comp_apply, hv, ha (by decide), zero_smul]
  · intro j
    cases j with
    | zero =>
      have e : cartan s p 0 = -centralLetter s p := Subtype.ext (neg_neg _).symm
      rw [AlgHom.comp_apply, e, map_neg, atLevel_centralLetter, map_neg, map_neg, map_neg, neg_neg,
        AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
      rfl
    | succ j => exact hw j
  · intro x hx
    obtain ⟨y, hy⟩ := h.cyclic (atLevel hi z x) hx
    exact ⟨intoShifted s p y, by simpa only [AlgHom.comp_apply, atLevel_intoShifted] using hy⟩

end W1Infinity.Yangian.Shifted
