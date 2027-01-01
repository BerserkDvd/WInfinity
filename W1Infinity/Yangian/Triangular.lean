module

public import W1Infinity.Yangian.AffineYangian

/-!
# Triangular spanning with either half shifted

Over any commutative ring, a representation of the affine Yangian satisfies triangular
spanning for the operators with arbitrary lower bounds on the indices of the two halves.
The proof (`Relations.triangular_le`) uses only the mixed bracket and the relations
between the Cartan and each half. No order inside a half is prescribed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {σ₂ σ₃ : R} {E F Ψ : ℕ → A}

namespace Relations

private theorem bracket_mem {X : ℕ → A} {s c : R}
    (hc : ∀ i j, cubic s Ψ X i j = c • anti (Ψ i) (X j))
    (h₀ : ∀ j, ⁅Ψ 0, X j⁆ = 0) (h₁ : ∀ j, ⁅Ψ 1, X j⁆ = 0)
    {d : ℕ} {S : Submodule R A} (h₂ : ∀ j, ⁅Ψ 2, X (j + d)⁆ ∈ S)
    (ho : (∀ i j, Ψ i * X (j + d) ∈ S) ∨ (∀ i j, X (j + d) * Ψ i ∈ S)) (i j : ℕ) :
    ⁅Ψ i, X (j + d)⁆ ∈ S := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    match i with
    | 0 => rw [h₀]; exact S.zero_mem
    | 1 => rw [h₁]; exact S.zero_mem
    | 2 => exact h₂ j
    | i + 3 =>
      have ha : anti (Ψ i) (X (j + d)) ∈ S := by
        have hb := ih i (by omega) j
        rw [Ring.lie_def] at hb
        rcases ho with h | h
        · exact S.add_mem (h i j) ((S.sub_mem_iff_right (h i j)).mp hb)
        · exact S.add_mem ((S.sub_mem_iff_left (h i j)).mp hb) (h i j)
      have e := hc i (j + d)
      rw [cubic, show j + d + 1 = j + 1 + d by omega, show j + d + 2 = j + 2 + d by omega,
        show j + d + 3 = j + 3 + d by omega] at e
      have m := S.smul_mem c ha
      rw [← e, S.add_mem_iff_left (S.smul_mem s
        (S.sub_mem (ih (i + 1) (by omega) j) (ih i (by omega) (j + 1)))),
        S.sub_mem_iff_left (ih i (by omega) (j + 3)),
        S.add_mem_iff_left (S.smul_mem (3 : R) (ih (i + 1) (by omega) (j + 2))),
        S.sub_mem_iff_left (S.smul_mem (3 : R) (ih (i + 2) (by omega) (j + 1)))] at m
      exact m

variable (h : Relations σ₂ σ₃ E F Ψ)
include h

/-- A Cartan letter passes a raising letter without decreasing its index. -/
theorem psi_mul_e_mem {S : Submodule R A} {d : ℕ}
    (he : ∀ j, E (j + d) ∈ S) (hp : ∀ i j, E (j + d) * Ψ i ∈ S) (i j : ℕ) :
    Ψ i * E (j + d) ∈ S := by
  have m := bracket_mem (fun a b => sub_eq_zero.mp (h.psie a b)) h.psi0_e h.psi1_e
    (fun k => by rw [h.psi2_e]; exact S.smul_mem _ (he k)) (.inr hp) i j
  rw [Ring.lie_def, S.sub_mem_iff_left (hp i j)] at m
  exact m

/-- A lowering letter passes a Cartan letter without decreasing the lowering index. -/
theorem f_mul_psi_mem {S : Submodule R A} {d : ℕ}
    (hf : ∀ j, F (j + d) ∈ S) (hp : ∀ i j, Ψ i * F (j + d) ∈ S) (i j : ℕ) :
    F (j + d) * Ψ i ∈ S := by
  have hc (a b : ℕ) : cubic σ₂ Ψ F a b = (-σ₃) • anti (Ψ a) (F b) := by
    rw [neg_smul, ← add_eq_zero_iff_eq_neg]
    exact h.psif a b
  have m := bracket_mem hc h.psi0_f h.psi1_f
    (fun k => by rw [h.psi2_f]; exact S.neg_mem (S.smul_mem _ (hf k))) (.inl hp) i j
  rw [Ring.lie_def, S.sub_mem_iff_right (hp i j)] at m
  exact m

omit h in
/-- Products of three words, with arbitrary lower cuts on the raising and lowering indices. -/
def triangularWords (E F Ψ : ℕ → A) (d b : ℕ) : Set A :=
  {x | ∃ u v w : List ℕ, x = (u.map (fun j => E (j + d))).prod *
    ((v.map Ψ).prod * (w.map (fun j => F (j + b))).prod)}

variable (d b : ℕ)

local notation "T" => Submodule.span R (triangularWords E F Ψ d b)
local notation "U" => (fun j => E (j + d))
local notation "V" => (fun j => F (j + b))

omit h in
private theorem mul_span {a : A}
    (ha : ∀ u v w : List ℕ, a * ((u.map U).prod * ((v.map Ψ).prod * (w.map V).prod)) ∈ T)
    (x : A) (hx : x ∈ T) : a * x ∈ T := by
  have hle : T ≤ (T).comap (LinearMap.mulLeft R a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, w, rfl⟩
    exact ha u v w
  exact hle hx

omit h in
private theorem e_span (j : ℕ) : ∀ x ∈ T, E (j + d) * x ∈ T := by
  apply mul_span
  intro u v w
  exact Submodule.subset_span ⟨j :: u, v, w, by simp only [List.map_cons, List.prod_cons, mul_assoc]⟩

private theorem psi_span (i : ℕ) : ∀ x ∈ T, Ψ i * x ∈ T := by
  apply mul_span
  intro u v w
  induction u generalizing i with
  | nil =>
    exact Submodule.subset_span ⟨[], i :: v, w, by simp [mul_assoc]⟩
  | cons j u ih =>
    let y := (u.map U).prod * ((v.map Ψ).prod * (w.map V).prod)
    have hy : y ∈ T := Submodule.subset_span ⟨u, v, w, rfl⟩
    have hm := h.psi_mul_e_mem (S := (T).comap (LinearMap.mulRight R y)) (d := d)
      (fun k => e_span d b k y hy) (fun m k => by
        change E (k + d) * Ψ m * y ∈ T
        rw [mul_assoc]
        exact e_span d b k _ (ih m)) i j
    change Ψ i * E (j + d) * y ∈ T at hm
    simpa only [y, List.map_cons, List.prod_cons, mul_assoc] using hm

private theorem f_span (j : ℕ) : ∀ x ∈ T, F (j + b) * x ∈ T := by
  apply mul_span
  intro u v w
  induction u with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul]
    induction v generalizing j with
    | nil =>
      exact Submodule.subset_span ⟨[], [], j :: w, by simp⟩
    | cons i v ih =>
      let y := (v.map Ψ).prod * (w.map V).prod
      have hm := h.f_mul_psi_mem (S := (T).comap (LinearMap.mulRight R y)) (d := b) ih
        (fun m k => by
          change Ψ m * F (k + b) * y ∈ T
          rw [mul_assoc]
          exact h.psi_span d b m _ (ih k)) i j
      change F (j + b) * Ψ i * y ∈ T at hm
      simpa only [y, List.map_cons, List.prod_cons, mul_assoc] using hm
  | cons k u ih =>
    let y := (u.map U).prod * ((v.map Ψ).prod * (w.map V).prod)
    have hy : y ∈ T := Submodule.subset_span ⟨u, v, w, rfl⟩
    have eq : F (j + b) * E (k + d) = E (k + d) * F (j + b) - Ψ (k + d + (j + b)) := by
      rw [← h.ef, Ring.lie_def, sub_sub_cancel]
    have m := (T).sub_mem (e_span d b k _ ih) (h.psi_span d b (k + d + (j + b)) y hy)
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    change F (j + b) * (E (k + d) * y) ∈ T
    rw [← mul_assoc, eq, sub_mul, mul_assoc]
    exact m

/-- Every element of the algebra generated by the three families with lower cuts
is a linear combination of words in raising, Cartan, lowering order. -/
theorem triangular_le :
    (Algebra.adjoin R (Set.range U ∪ Set.range V ∪ Set.range Ψ)).toSubmodule ≤ T := by
  intro a ha
  change a ∈ Algebra.adjoin R _ at ha
  have one : (1 : A) ∈ T := Submodule.subset_span ⟨[], [], [], by simp⟩
  suffices ∀ x ∈ T, a * x ∈ T by simpa only [mul_one] using this 1 one
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact e_span d b j
    · exact h.f_span d b j
    · exact h.psi_span d b j
  | algebraMap r =>
    intro x hx
    rw [← Algebra.smul_def]
    exact (T).smul_mem r hx
  | add x y _ _ hx hy =>
    intro z hz
    rw [add_mul]
    exact (T).add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy =>
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy _ hz)

end Relations

namespace AffineYangian

variable (σ₂ σ₃ : R)
local notation "Y" => AffineYangian σ₂ σ₃

/-- If an operator family generates the algebra with its Cartan and opposite family,
the triangular words span. This statement needs no rational scalars. -/
theorem triangular_span (X Z H : ℕ → Y) {s p : R} (h : Relations s p X Z H)
    (hg : Algebra.adjoin R (Set.range X ∪ Set.range Z ∪ Set.range H) = ⊤) :
    Submodule.span R (Relations.triangularWords X Z H 0 0) = ⊤ := by
  have ht := h.triangular_le 0 0
  simp only [Nat.add_zero, hg] at ht
  exact top_unique ht

private theorem adjoin_all :
    Algebra.adjoin R (Set.range (e σ₂ σ₃) ∪ Set.range (f σ₂ σ₃) ∪ Set.range (psi σ₂ σ₃)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x => ?_
  induction x using AffineYangian.induction with
  | scalar r => exact Subalgebra.algebraMap_mem _ r
  | he j => exact Algebra.subset_adjoin (.inl (.inl ⟨j, rfl⟩))
  | hf j => exact Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩))
  | hpsi j => exact Algebra.subset_adjoin (.inr ⟨j, rfl⟩)
  | add _ _ ha hb => exact add_mem ha hb
  | mul _ _ ha hb => exact mul_mem ha hb

/-- Linear triangular spanning of the affine Yangian over any commutative ring. -/
theorem span_triangularWords :
    Submodule.span R (Relations.triangularWords (e σ₂ σ₃) (f σ₂ σ₃) (psi σ₂ σ₃) 0 0) = ⊤ :=
  triangular_span σ₂ σ₃ _ _ _ (relations σ₂ σ₃) (adjoin_all σ₂ σ₃)

private theorem chart_products (X Z H : ℕ → Y)
    (ht : Submodule.span R (Relations.triangularWords X Z H 0 0) = ⊤)
    (S T : Subalgebra R (Y)) (hx : ∀ i, X i ∈ S) (hz : ∀ i, Z i ∈ T) (hh : ∀ i, H i ∈ T) :
    Submodule.span R {y | ∃ a ∈ S, ∃ b ∈ T, a * b = y} = ⊤ := by
  have prod (U : Subalgebra R (Y)) (f : ℕ → Y) (hf : ∀ i, f i ∈ U) (l : List ℕ) : (l.map f).prod ∈ U := by
    induction l with
    | nil => exact U.one_mem
    | cons i l ih => exact U.mul_mem (hf i) ih
  apply top_unique
  rw [← ht]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, v, w, rfl⟩
  exact ⟨_, prod S X hx u, _, T.mul_mem (prod T H hh v) (prod T Z hz w), rfl⟩

/-- Products of elements of the two charts span in both orders. It suffices that
the first chart contain all lowerers, the second all raisers and both the Cartan. -/
theorem span_chart_products (S T : Subalgebra R (Y)) (hf : ∀ i, f σ₂ σ₃ i ∈ S)
    (he : ∀ i, e σ₂ σ₃ i ∈ T) (hs : ∀ i, psi σ₂ σ₃ i ∈ S) (ht : ∀ i, psi σ₂ σ₃ i ∈ T) :
    Submodule.span R {y | ∃ a ∈ S, ∃ b ∈ T, a * b = y} = ⊤ ∧
    Submodule.span R {y | ∃ a ∈ T, ∃ b ∈ S, a * b = y} = ⊤ := by
  have gen : Algebra.adjoin R (Set.range (f σ₂ σ₃) ∪ Set.range (e σ₂ σ₃) ∪ Set.range (-psi σ₂ σ₃)) = ⊤ := by
    apply top_unique
    rw [← adjoin_all σ₂ σ₃, Algebra.adjoin_le_iff]
    rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (.inl (.inl ⟨j, rfl⟩))
    · exact neg_mem_iff.mp (Algebra.subset_adjoin (.inr ⟨j, rfl⟩))
  exact ⟨chart_products σ₂ σ₃ _ _ _ (triangular_span σ₂ σ₃ _ _ _ (relations σ₂ σ₃).symm gen)
    S T hf he (fun j => T.neg_mem (ht j)), chart_products σ₂ σ₃ _ _ _ (span_triangularWords σ₂ σ₃) T S he hf hs⟩

end AffineYangian

end W1Infinity.Yangian
