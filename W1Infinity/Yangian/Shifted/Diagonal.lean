module

public import VertexAlgebraTools.Induction.OrderedWeights
public import W1Infinity.Yangian.Restriction.M2Highest
public import W1Infinity.Yangian.Cuts.LoopDegree

/-!
# Diagonal and lowering modes in the original M2 presentation

Every highest vector defined by the chart has a scalar action of each diagonal
mode and is killed by every original mode of strictly negative charge.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools VertexAlgebraTools.OrderedWeights AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {s p : K} {M N : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

variable [Algebra ℚ K] in
/-- A simple cyclic M2 highest vector with weights for the actual diagonal modes. -/
structure DiagonalHighest (π : M2 s p →ₐ[K] Module.End K M) (c : ℕ → K) (v : M) : Prop where
  ne : v ≠ 0
  kill : ∀ n m, n < m → π (M2.t s p n m) v = 0
  weight : ∀ n, π (M2.t s p n n) v = c n • v
  cyclic : ∀ x, π x v ≠ 0 → ∃ y, π y (π x v) = v

private abbrev Label := ℕ ⊕ ℕ ⊕ ℕ

private def letter (s p : K) : Label → shifted s p
  | .inl j => up s p j
  | .inr (.inl j) => cartan s p j
  | .inr (.inr j) => down s p j

private def deg : Label → ℤ
  | .inl _ => 2
  | .inr (.inl _) => 0
  | .inr (.inr _) => -2

private theorem letter_span (x : shifted s p) :
    x ∈ Submodule.span K (words (letter s p) deg) := by
  let L := (shifted s p).val.toLinearMap
  let T := Submodule.span K (words (letter s p) deg)
  have h : Submodule.span K (Relations.triangularWords (e s p) (f s p) (psi s p) 1 0) ≤ T.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, w, rfl⟩
    let l : List Label := u.map Sum.inl ++ (v.map (Sum.inr ∘ Sum.inl) ++ w.map (Sum.inr ∘ Sum.inr))
    have hl : l.Pairwise (fun i j => deg j ≤ deg i) := by
      simp [l, List.pairwise_append, List.pairwise_map, deg]
      exact ⟨List.pairwise_of_forall (by simp), List.pairwise_of_forall (by simp), List.pairwise_of_forall (by simp)⟩
    refine ⟨_, Submodule.subset_span ⟨l, hl, rfl⟩, ?_⟩
    simp [L, l, List.map_map, Function.comp_def, letter, up, down, cartan]
  obtain ⟨y, hy, he⟩ := h ((relations s p).triangular_le 1 0 (show x.val ∈ shifted s p from x.property))
  exact (show y = x from Subtype.ext he) ▸ hy

private theorem letter_degree (s p : K) (i : Label) :
    cartan s p 2 * letter s p i - letter s p i * cartan s p 2 = (deg i : K) • letter s p i := by
  rcases i with j | j | j
  · simp only [deg, Int.cast_ofNat]
    exact Subtype.ext ((relations s p).psi2_e (j+1))
  · simp only [deg, Int.cast_zero, zero_smul]
    exact Subtype.ext ((relations s p).psipsi 2 j)
  · simp only [deg, Int.cast_neg, Int.cast_ofNat, neg_smul]
    exact Subtype.ext ((relations s p).psi2_f j)

variable [Algebra ℚ K] {hi : Function.Bijective (centralEvaluation s p)} {z : K}
  {π : M2 s p →ₐ[K] Module.End K M} {τ : M2 s p →ₐ[K] Module.End K N}
  {w : ℕ → K} {v : M} {v' : N}

/-- The commutator with the second Cartan element before specializing the level. -/
theorem intoShifted_degree (s p : K) (n m : ℕ) :
    cartan s p 2 * intoShifted s p (M2.t s p n m) - intoShifted s p (M2.t s p n m) * cartan s p 2 =
      (2 * ((n : K) - m)) • intoShifted s p (M2.t s p n m) := by
  apply Subtype.ext
  change ⁅psi s p 2, m2ToYangian s p (M2.t s p n m)⁆ = _ • m2ToYangian s p (M2.t s p n m)
  rw [m2ToYangian_t, m2Mode_charge]

/-- Original nonpositive modes have common eigenvalues for equal Cartan sequences. -/
theorem M2Highest.common_t (h : M2Highest hi z π w v) (k : M2Highest hi z τ w v')
    (n m : ℕ) (hn : n ≤ m) : common π τ v v' (2 * ((n : ℤ) - m)) (M2.t s p n m) := by
  unfold M2Highest at h k
  have ht : ∀ i, deg i ≤ 0 →
      common (π.comp (atLevel hi z)) (τ.comp (atLevel hi z)) v v' (deg i) (letter s p i) := by
    rintro (j | j | j) hj
    · simp [deg] at hj
    · exact ⟨_, by simp [deg], h.weight j, k.weight j⟩
    · exact ⟨0, fun _ => rfl, by rw [zero_smul]; exact h.kill j, by rw [zero_smul]; exact k.kill j⟩
  have he := intoShifted_degree s p n m
  have hc := common_of_degree (letter s p) deg ht (letter_degree s p)
    (letter_span (intoShifted s p (M2.t s p n m))) (n := 2 * ((n : ℤ)-m)) (by omega) (by push_cast; exact he)
  simpa only [common, AlgHom.comp_apply, atLevel_intoShifted] using hc

/-- Every Cartan highest vector is highest for the diagonal M2 modes. -/
theorem M2Highest.diagonal (h : M2Highest hi z π w v) :
    ∃ c, DiagonalHighest π c v := by
  choose c _ hc _ using fun n => h.common_t h n n le_rfl
  refine ⟨c, (show SimpleHighest _ _ _ from h).ne, ?_, hc, h.returns⟩
  intro n m hn
  obtain ⟨a, ha, hv, _⟩ := h.common_t h n m hn.le
  rw [hv, ha (by omega), zero_smul]

end W1Infinity.Yangian.Shifted
