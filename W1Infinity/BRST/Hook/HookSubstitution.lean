module

public import VertexAlgebraTools.LeadingTerms.CreationOperators
public import W1Infinity.BRST.Hook.HookLetters

/-!
# The map from the leading parts to the free fields

The leading part of a vector in the affine algebra of `𝔭` is a polynomial in the letters `Ê_rs₍₋ₘ₎`. This file
contains the linear map `Φ` from these polynomials to the algebra `hookFree K p n` of the free fields `c_k`, `y_a`,
`x_a` that is used for the upper bound of the coset, and a map `ψ` in the other direction. `Φ` replaces the letters by
the operators

    Ê_{i,0}₍ₘ₎ ↦ c_i₍ₘ₎,      Ê_{a,0}₍ₘ₎ ↦ y_a₍ₘ₎,      Ê_{n-1,a}₍ₘ₎ ↦ x_a₍ₘ₋ₙ₎,

and the other letters by zero. The map `ψ` replaces the letters by the operators

    c_i₍ₘ₎ ↦ ∑_j Ê_{i+j,j}₍ₘ₎,      y_a₍ₘ₎ ↦ Ê_{a,0}₍ₘ₎,      x_a₍ₘ₎ ↦ Ê_{n-1,a}₍ₘ₊ₙ₎.

* `freeOp p x m`: the operator on the free fields that belongs to the letter `Ê_x₍ₘ₎`.
* `IsSubstitution Φ ψ`: the characterization of the maps `Φ` and `ψ`. They exist (`exists_substitution`).
* `IsSubstitution.mem`: the image of `Φ` is contained in the span of the words with the letters `c_k₍₋ₘ₎`, `y_a₍₋ₘ₎`,
  `m ≥ 1`, and `x_a₍₋ₘ₎`, `m ≥ n + 1`.
* `IsSubstitution.back_freeOp`: the composition `ψΦ` is the substitution of the letters by the projection
  `centralizerProj`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n)

/-! ### The operators that belong to the letters -/

variable (n) in
omit [Fintype I] [DecidableEq I] in
/-- The shift of the modes that belongs to a free field: `n` for `x_a`, and zero for `c_k` and `y_a`. -/
def modeShift : Fin n ⊕ (I ⊕ I) → ℕ
  | .inl _ => 0
  | .inr (.inl _) => n
  | .inr (.inr _) => 0

variable (K) in
/-- **The operator on the free fields that belongs to the letter** `Ê_x₍ₘ₎`. -/
def freeOp (x : Row n I × Row n I) (m : ℤ) : Module.End K (hookFree K p n).Voa :=
  (toFree x).elim 0 fun g => Voa.op (hookFree K p n) g (m - modeShift n g)

section Kinds

omit [Algebra ℚ K] [Fintype I]

/-- The operator that belongs to a current of the block. -/
theorem freeOp_inl_inl (i j : Fin n) (m : ℤ) (v : (hookFree K p n).Voa) :
    freeOp K p ((.inl i : Row n I), .inl j) m v = if (j : ℕ) = 0 then Voa.op _ (.inl i) m v else 0 := by
  by_cases hj : (j : ℕ) = 0
  · have h : toFree ((.inl i : Row n I), (.inl j : Row n I)) = some (.inl i) := ite_eq_left hj
    rw [freeOp, h, ite_eq_left hj]
    exact congrArg (fun m => Voa.op _ (.inl i) m v) (sub_zero m)
  · have h : toFree ((.inl i : Row n I), (.inl j : Row n I)) = none := ite_eq_right hj
    rw [freeOp, h, ite_eq_right hj]
    rfl

/-- The operator that belongs to a current `Ê_ia`. -/
theorem freeOp_inl_inr (i : Fin n) (a : I) (m : ℤ) (v : (hookFree K p n).Voa) :
    freeOp K p ((.inl i : Row n I), .inr a) m v =
      if (i : ℕ) + 1 = n then Voa.op _ (.inr (.inl a)) (m - n) v else 0 := by
  by_cases hi : (i : ℕ) + 1 = n
  · have h : toFree ((.inl i : Row n I), (.inr a : Row n I)) = some (.inr (.inl a)) := ite_eq_left hi
    rw [freeOp, h, ite_eq_left hi]
    rfl
  · have h : toFree ((.inl i : Row n I), (.inr a : Row n I)) = none := ite_eq_right hi
    rw [freeOp, h, ite_eq_right hi]
    rfl

/-- The operator that belongs to a current `Ê_aj`. -/
theorem freeOp_inr_inl (a : I) (j : Fin n) (m : ℤ) (v : (hookFree K p n).Voa) :
    freeOp K p ((.inr a : Row n I), .inl j) m v = if (j : ℕ) = 0 then Voa.op _ (.inr (.inr a)) m v else 0 := by
  by_cases hj : (j : ℕ) = 0
  · have h : toFree ((.inr a : Row n I), (.inl j : Row n I)) = some (.inr (.inr a)) := ite_eq_left hj
    rw [freeOp, h, ite_eq_left hj]
    exact congrArg (fun m => Voa.op _ (.inr (.inr a)) m v) (sub_zero m)
  · have h : toFree ((.inr a : Row n I), (.inl j : Row n I)) = none := ite_eq_right hj
    rw [freeOp, h, ite_eq_right hj]
    rfl

/-- To the currents of `𝔤𝔩(M|L)` there belongs the operator zero. -/
theorem freeOp_inr_inr (a b : I) (m : ℤ) (v : (hookFree K p n).Voa) :
    freeOp K p ((.inr a : Row n I), .inr b) m v = 0 := rfl

end Kinds

/-! ### The linear maps -/

variable {p q} {Ψ : K} {Φ : (commOPE K (negOPE p q Ψ).par).Voa →ₗ[K] (hookFree K p n).Voa}
  {ψ : (hookFree K p n).Voa →ₗ[K] (commOPE K (negOPE p q Ψ).par).Voa}

variable (Φ ψ) in
omit [Algebra ℚ K] in
/-- **The substitution** `Φ` of the letters `Ê_x₍₋ₘ₎` by free fields, and the map `ψ` in the other direction. -/
structure IsSubstitution : Prop where
  /-- `Φ` preserves the vacuum. -/
  vac : Φ (Voa.vac _) = Voa.vac _
  /-- `Φ` replaces the letters by the operators `freeOp`. -/
  op : ∀ x m s, m < 0 → Φ (Voa.op _ x m s) = freeOp K p x.1 m (Φ s)
  /-- `ψ` preserves the vacuum. -/
  back_vac : ψ (Voa.vac _) = Voa.vac _
  /-- `ψ` replaces the letters by the modes of the combinations `backLetter`. -/
  back_op : ∀ g m v, m < 0 → ψ (Voa.op _ g m v) = opl _ (m + modeShift n g) (backLetter K q g) (ψ v)

variable (p q Ψ) in
/-- **The substitution exists.** -/
theorem exists_substitution : ∃ (Φ : (commOPE K (negOPE p q Ψ).par).Voa →ₗ[K] (hookFree K p n).Voa)
    (ψ : (hookFree K p n).Voa →ₗ[K] (commOPE K (negOPE p q Ψ).par).Voa), IsSubstitution Φ ψ := by
  obtain ⟨Φ, h1, h2⟩ := exists_freeLift (par := (negOPE p q Ψ).par) (fun x m => freeOp K p x.1 m) (by
    intro x y l m hl hm v
    unfold freeOp
    rcases hx : toFree x.1 with _ | g
    · simp
    · rcases hy : toFree y.1 with _ | g'
      · simp
      · have h3 := heisPairOPE_op_op (fun _ => 0) p g g' (l := l - modeShift n g) (m := m - modeShift n g')
          (by omega) (by omega) v
        rw [LinearOPE.sg, ← (toFree_spec p q hx).1, ← (toFree_spec p q hy).1] at h3
        exact h3) (Voa.vac (hookFree K p n))
  obtain ⟨ψ, h3, h4⟩ := exists_creationLift (heisPairOPE_isLie (fun _ : Fin n => (0 : K)) p) (heisPairOPE_lin _ p)
    (fun g m => opl (commOPE K (negOPE p q Ψ).par) (m + modeShift n g) (backLetter K q g))
    (fun g g' l m _ _ v => opl_opl (fun y hy => (backLetter_spec p q g y hy).1)
      (fun y hy => (backLetter_spec p q g' y hy).1) _ _ v) (Voa.vac _)
  exact ⟨Φ, ψ, h1, h2, h3, h4⟩

namespace IsSubstitution

variable (h : IsSubstitution Φ ψ)
include h

omit [Algebra ℚ K]

/-- **The composition `ψΦ`** is the substitution of the letters by the projection `centralizerProj`. -/
theorem back_freeOp (x : Neg I q) {m : ℤ} (hm : m < 0) (s : (commOPE K (negOPE p q Ψ).par).Voa) :
    ψ (Φ (Voa.op _ x m s)) = opl _ m (centralizerProj K q x) (ψ (Φ s)) := by
  rw [h.op x m s hm]
  unfold freeOp centralizerProj
  rcases toFree x.1 with _ | g
  · exact (map_zero ψ).trans (by simp)
  · refine (h.back_op g (m - modeShift n g) (Φ s) (by omega)).trans ?_
    rw [sub_add_cancel]
    rfl

/-- The image of `Φ` is contained in the span of the words with the letters `c_k₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and
`x_a₍₋ₘ₎`, `m ≥ n + 1`. -/
theorem mem (s : (commOPE K (negOPE p q Ψ).par).Voa) :
    Φ s ∈ Submodule.span K {v | ∃ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ),
      (∀ c ∈ l, c.2 < 0 ∧ ∀ a, c.1 = .inr (.inl a) → c.2 < -n) ∧ v = Voa.word (hookFree K p n) l} := by
  set S := Submodule.span K {v | ∃ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ),
    (∀ c ∈ l, c.2 < 0 ∧ ∀ a, c.1 = .inr (.inl a) → c.2 < -n) ∧ v = Voa.word (hookFree K p n) l}
  have key : S.comap Φ = ⊤ := by
    refine Voa.eq_top_of_creation_mem _ ?_ fun x m s hm hs => ?_
    · change Φ _ ∈ S
      rw [h.vac]
      exact Submodule.subset_span ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
    · change Φ _ ∈ S
      rw [h.op x m s hm]
      unfold freeOp
      rcases toFree x.1 with _ | g
      · exact zero_mem _
      · have hs : Φ s ∈ S := hs
        refine (Submodule.span_le (p := S.comap (Voa.op (hookFree K p n) g (m - modeShift n g)))).mpr ?_ hs
        rintro _ ⟨l, hl, rfl⟩
        refine Submodule.subset_span ⟨(g, m - modeShift n g) :: l,
          List.forall_mem_cons.mpr ⟨⟨?_, fun a ha => ?_⟩, hl⟩, rfl⟩
        · change m - (modeShift n g : ℤ) < 0
          omega
        · have h2 : modeShift n g = n := by rw [show g = .inr (.inl a) from ha]; rfl
          change m - (modeShift n g : ℤ) < -n
          omega
  exact (key ▸ Submodule.mem_top : s ∈ S.comap Φ)

end IsSubstitution

end W1Infinity.BRST.Hook.CosetBound
