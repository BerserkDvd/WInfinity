module

public import W1Infinity.Yangian.AffineYangian

/-!
# Change of coefficients for the affine Yangian

Specialization acts on scalars and preserves the mode labels. The presentation over a
commutative ring suffices for the construction and its identity and composition laws.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S]
  (g : R →+* S) {σ₂ σ₃ : R} {τ₂ τ₃ : S} (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃)

include h₂ h₃ in
/-- Restricting scalars preserves all the Yangian relations. -/
theorem Relations.restrict {A : Type*} [Ring A] [Algebra R A] [Algebra S A]
    (hs : ∀ (r : R) (x : A), r • x = g r • x) {E F Ψ : ℕ → A}
    (h : Relations τ₂ τ₃ E F Ψ) : Relations σ₂ σ₃ E F Ψ where
  ef := h.ef
  psipsi := h.psipsi
  ee i j := by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.ee i j
  ff i j := by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.ff i j
  psie i j := by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.psie i j
  psif i j := by simpa only [cubic, hs, map_ofNat, h₂, h₃] using h.psif i j
  psi0_e := h.psi0_e
  psi0_f := h.psi0_f
  psi1_e := h.psi1_e
  psi1_f := h.psi1_f
  psi2_e i := by simpa only [hs, map_ofNat] using h.psi2_e i
  psi2_f i := by simpa only [hs, map_ofNat] using h.psi2_f i
  serre_e := h.serre_e
  serre_f := h.serre_f

namespace AffineYangian

/-- The map of the presented algebras induced by change of parameters. -/
def specialize (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃) : AffineYangian σ₂ σ₃ →+* AffineYangian τ₂ τ₃ :=
  letI : Algebra R (AffineYangian τ₂ τ₃) := Algebra.compHom (AffineYangian τ₂ τ₃) g
  have hs : ∀ (r : R) (x : AffineYangian τ₂ τ₃), r • x = g r • x :=
    fun r x => (Algebra.smul_def r x).trans (Algebra.smul_def (g r) x).symm
  (lift (Relations.restrict g h₂ h₃ hs (relations τ₂ τ₃))).toRingHom

/-- Specialization takes each raising generator to the one with the same index. -/
@[simp] theorem specialize_e (j : ℕ) : specialize g h₂ h₃ (e σ₂ σ₃ j) = e τ₂ τ₃ j := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_e]

/-- Specialization takes each lowering generator to the one with the same index. -/
@[simp] theorem specialize_f (j : ℕ) : specialize g h₂ h₃ (f σ₂ σ₃ j) = f τ₂ τ₃ j := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_f]

/-- Specialization preserves the index of each Cartan generator. -/
@[simp] theorem specialize_psi (j : ℕ) : specialize g h₂ h₃ (psi σ₂ σ₃ j) = psi τ₂ τ₃ j := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_psi]

/-- Specialization agrees with the coefficient homomorphism on scalars. -/
@[simp] theorem specialize_scalar (r : R) :
    specialize g h₂ h₃ (algebraMap R _ r) = algebraMap S _ (g r) := by
  unfold specialize
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl

/-- Specialization acts semilinearly. -/
theorem specialize_smul (r : R) (x : AffineYangian σ₂ σ₃) :
    specialize g h₂ h₃ (r • x) = g r • specialize g h₂ h₃ x := by
  rw [Algebra.smul_def, map_mul, specialize_scalar, Algebra.smul_def]

include h₂ h₃ in
/-- A surjective map of coefficients gives a surjective map of the presented algebras. -/
theorem specialize_surjective (hg : Function.Surjective g) :
    Function.Surjective (specialize g h₂ h₃) := by
  intro x
  induction x using induction with
  | scalar s =>
    obtain ⟨r, rfl⟩ := hg s
    exact ⟨_, specialize_scalar g h₂ h₃ r⟩
  | he j => exact ⟨_, specialize_e g h₂ h₃ j⟩
  | hf j => exact ⟨_, specialize_f g h₂ h₃ j⟩
  | hpsi j => exact ⟨_, specialize_psi g h₂ h₃ j⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

/-- The identity specialization fixes all elements of the affine Yangian. -/
@[simp] theorem specialize_id (x : AffineYangian σ₂ σ₃) : specialize (RingHom.id R) rfl rfl x = x := by
  induction x using induction <;> simp_all only [specialize_scalar, RingHom.id_apply, specialize_e,
    specialize_f, specialize_psi, map_add, map_mul]

/-- Consecutive changes of the two parameters agree with their composite. -/
theorem specialize_comp {U : Type*} [CommRing U] (k : S →+* U)
    {υ₂ υ₃ : U} (k₂ : k τ₂ = υ₂) (k₃ : k τ₃ = υ₃) (x : AffineYangian σ₂ σ₃) :
    specialize k k₂ k₃ (specialize g h₂ h₃ x) =
      specialize (k.comp g) ((congrArg k h₂).trans k₂) ((congrArg k h₃).trans k₃) x := by
  induction x using induction <;> simp_all only [specialize_scalar, RingHom.comp_apply, specialize_e,
    specialize_f, specialize_psi, map_add, map_mul]

end AffineYangian
end W1Infinity.Yangian
