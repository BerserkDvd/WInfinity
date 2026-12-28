module

public import W1Infinity.BRST.Hook.BRSTCorner

import W1Infinity.SimpleQuotient
import Mathlib.Tactic.Ring

/-!
# The BRST definition of the corner algebras agrees with the free field definition, and triality

For irrational `Ψ` let `Y_{L,M,N}[Ψ] = brstCorner L M N Ψ` be the algebra of Gaiotto and Rapčák (arXiv:1703.00982),
defined by Drinfeld–Sokolov and BRST reduction (`W1Infinity.BRST.Hook.BRSTCorner`). For all numbers `L`, `M`, `N`:

* `nonempty_YAlgebra_equiv_brstCorner`: it is isomorphic to the algebra `Y_{N₁N₂N₃}` that is defined by free fields, for
  `(N₁, N₂, N₃) = (L, M, N)` and `Ψ = -ε₂/ε₁`. So it is a quotient of `W_{1+∞}`, a conjecture of Procházka and Rapčák,
  arXiv:1711.06888, §2.3. For generic `Ψ` see Creutzig, Kovalchuk, Linshaw, Song, Suh, arXiv:2612.08865, Theorem 6.2.
* **Triality**: `Y_{L,M,N}[Ψ] ≅ Y_{M,L,N}[1/Ψ]` (`nonempty_brstCorner_equiv_inv`). This is the main conjecture of
  arXiv:1703.00982 (§1.1), stated there for all `Ψ`.
* `Y_{L,M,N}[Ψ] ≅ Y_{L,N,M}[1-Ψ]` (`nonempty_brstCorner_equiv_one_sub`). This symmetry can be read off from the
  definition. Together with the first one it generates the group of the permutations of the three labels.

The isomorphisms can be chosen such that they respect the conformal vectors and hence the conformal weights
(`exists_YAlgebra_equiv_brstCorner`, `exists_brstCorner_equiv_inv`, `exists_brstCorner_equiv_one_sub`). For `LMN = 0`
and generic `Ψ` both conjectures were proved by T. Creutzig and A. Linshaw (arXiv:2005.10234, Corollary 1.1).

*Proof.* The isomorphisms of `exists_YAlgebra_equiv_totalStress` and `exists_YAlgebra_equiv_matterH0` map the conformal
vector of the free field algebra to the class of the total conformal vector of the BRST complex. The free field algebra
does not change under a simultaneous permutation of `ε₁, ε₂, ε₃` and of the labels, and the isomorphism maps `T` to `T`
(`exists_triality_corner`). Here `Ψ = -ε₂/ε₁`. Creutzig and Linshaw suggested such a proof, arXiv:2005.10234, §1.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf Hook
open BundledVertexAlgebra (virasoroOfEq)

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### The two definitions agree -/

section Isomorphisms

/-- An isomorphism that respects the conformal vectors is not affected by the replacement of a vertex algebra
by an equal
one. -/
private theorem exists_equiv_virasoroOfEq {Y : Type*} [AddCommGroup Y] [Module K Y] [VertexAlgebra K Y]
    {A B : BundledVertexAlgebra K} (e : A = B) (v : VirasoroElement K B.carrier) {s : Y}
    (h : ∃ f : VertexAlgEquiv K Y B.carrier, f s = v.omega) :
    ∃ f : VertexAlgEquiv K Y A.carrier, f s = (virasoroOfEq e v).omega := by
  subst e; exact h

/-- In statements on isomorphisms with `Y_{L,M,N}` the labels can be replaced by equal numbers. -/
private theorem relabel {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) {L M N L' M' N' : ℕ} (hL : L = L') (hM : M = M')
    (hN : N = N') {Y : Type*} [AddCommGroup Y] [Module K Y] [VertexAlgebra K Y] {v : VirasoroElement K Y}
    (H : ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M N) Y,
      f (toY ε₁ ε₂ ε₃ h L M N (stress (ε₁ : K) ε₂ _)) = v.omega) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L' M' N') Y,
      f (toY ε₁ ε₂ ε₃ h L' M' N' (stress (ε₁ : K) ε₂ _)) = v.omega := by
  subst hL hM hN
  exact H

variable {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) (e : Ψ = -ε₂ / ε₁)
include hΨ e

/-- For irrational `Ψ = -ε₂/ε₁` the BRST reduction for `N = M` with its conformal vector is the free field algebra
`Y_{L,M,M}` with its conformal vector. -/
theorem exists_YAlgebra_equiv_matterBRSTVirasoro {k : ℕ} (p : Fin k → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p)) (matterH0 p Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) =
        (matterBRSTVirasoro p (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega := by
  obtain ⟨f, -, hf, -⟩ := exists_YAlgebra_equiv_matterH0 h hΨ e p
  exact ⟨f, hf.trans (matterCosetHom_cosetT p (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) Set.univ)⟩

/-- For irrational `Ψ = -ε₂/ε₁` the BRST reduction for `N = M + n` with its conformal vector is the free field algebra
`Y_{L,M,M+n}` with its conformal vector. -/
theorem exists_YAlgebra_equiv_hookBRSTVirasoro {k n : ℕ} (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + n)) (hookBRSTH0 p q Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) =
        (hookBRSTVirasoro p (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) q).omega := by
  obtain ⟨f, -, hf, -⟩ := exists_YAlgebra_equiv_totalStress h hΨ e p q
  exact ⟨f, hf⟩

/-- For irrational `Ψ = -ε₂/ε₁` the BRST reduction at the level `1 - Ψ` with its conformal vector is the free field
algebra `Y_{L,N+n,N}` with its conformal vector. -/
theorem exists_YAlgebra_equiv_hookBRSTVirasoro' {k n : ℕ} (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p + n) (evenCount p)) (hookBRSTH0 p q (1 - Ψ)),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) =
        (hookBRSTVirasoro p (ne_zero_of_irrational (one_sub_irrational hΨ))
          (ne_one_of_irrational (one_sub_irrational hΨ)) q).omega := by
  have h0 := ne_zero_of_irrational (one_sub_irrational hΨ)
  have h1 := ne_one_of_irrational (one_sub_irrational hΨ)
  obtain ⟨f, -, hf, -⟩ := exists_YAlgebra_equiv_hookCoset' h hΨ e p q
  have hf' : f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = ⟨hookField p q (1 - Ψ) 1, hookField_mem p q h0 h1 1⟩ :=
    Subtype.ext hf
  refine ⟨f.trans (hookCosetEquiv p q (one_sub_irrational hΨ)), ?_⟩
  exact (congrArg (hookCosetHom p q (1 - Ψ) Set.univ) hf').trans (hookCosetHom_hookField_one p q h0 h1 Set.univ)

/-- **The BRST definition and the free field definition of `Y_{L,M,N}` agree, with their conformal vectors**, for all
`L`, `M`, `N` and all irrational `Ψ = -ε₂/ε₁`. -/
theorem exists_YAlgebra_equiv_brstCorner (L M N : ℕ) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M N) (brstCorner L M N Ψ).carrier,
      f (toY ε₁ ε₂ ε₃ h L M N (stress (ε₁ : K) ε₂ _)) =
        (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega := by
  rcases lt_trichotomy M N with hl | rfl | hl
  · rw [brstVirasoro, dite_eq_left hl]
    have hN : evenCount (blockParity M L) + (N - M) = N := by rw [evenCount_blockParity, Nat.add_sub_cancel' hl.le]
    exact exists_equiv_virasoroOfEq _ _ (relabel h (oddCount_blockParity M L) (evenCount_blockParity M L) hN
      (exists_YAlgebra_equiv_hookBRSTVirasoro hΨ h e (blockParity M L) (middleColumn (Nat.sub_pos_of_lt hl))))
  · rw [brstVirasoro, dite_eq_right (lt_irrefl M), dite_eq_right (lt_irrefl M)]
    exact exists_equiv_virasoroOfEq _ _ (relabel h (oddCount_blockParity M L) (evenCount_blockParity M L)
      (evenCount_blockParity M L) (exists_YAlgebra_equiv_matterBRSTVirasoro hΨ h e (blockParity M L)))
  · rw [brstVirasoro, dite_eq_right hl.not_gt, dite_eq_left hl]
    have hM : evenCount (blockParity N L) + (M - N) = M := by rw [evenCount_blockParity, Nat.add_sub_cancel' hl.le]
    exact exists_equiv_virasoroOfEq _ _ (relabel h (oddCount_blockParity N L) hM (evenCount_blockParity N L)
      (exists_YAlgebra_equiv_hookBRSTVirasoro' hΨ h e (blockParity N L) (middleColumn (Nat.sub_pos_of_lt hl))))

/-- **The BRST definition and the free field definition of `Y_{L,M,N}` agree**, for all `L`, `M`, `N` and all irrational
`Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_brstCorner (L M N : ℕ) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M N) (brstCorner L M N Ψ).carrier) :=
  (exists_YAlgebra_equiv_brstCorner hΨ h e L M N).nonempty

end Isomorphisms

/-! ### Triality -/

section Triality

variable {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- Parameters `ε₁ = 1`, `ε₂ = -Ψ`, `ε₃ = Ψ - 1` for an irrational `Ψ`. -/
private theorem exists_epsilon : ∃ ε : Fin 3 → Kˣ, (ε 0 : K) + ε 1 + ε 2 = 0 ∧ (ε 0 : K) = 1 ∧ (ε 1 : K) = -Ψ ∧
    (ε 2 : K) = Ψ - 1 :=
  ⟨![1, Units.mk0 (-Ψ) (neg_ne_zero.mpr (ne_zero_of_irrational hΨ)),
    Units.mk0 (Ψ - 1) (sub_ne_zero.mpr (ne_one_of_irrational hΨ))], by simp; ring, by simp, by simp, by simp⟩

/-- A permutation `π` of the parameters `ε = (1, -Ψ, Ψ - 1)` and of the labels `N`, with `Ψ' = -ε₂/ε₁` for the permuted
parameters: there is an isomorphism that respects the conformal vectors. -/
private theorem exists_brstCorner_equiv_perm {ε : Fin 3 → Kˣ} (h : (ε 0 : K) + ε 1 + ε 2 = 0) (h0 : (ε 0 : K) = 1)
    (h1 : (ε 1 : K) = -Ψ) (N : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) {Ψ' : K} (hΨ' : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ')
    (h' : (ε (π 0) : K) + ε (π 1) + ε (π 2) = 0) (e' : Ψ' = -ε (π 1) / ε (π 0)) :
    ∃ g : VertexAlgEquiv K (brstCorner (N 0) (N 1) (N 2) Ψ).carrier
        (brstCorner (N (π 0)) (N (π 1)) (N (π 2)) Ψ').carrier,
      g (brstVirasoro (N 0) (N 1) (N 2) (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega =
        (brstVirasoro (N (π 0)) (N (π 1)) (N (π 2)) (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ')).omega := by
  obtain ⟨f, hf⟩ := exists_YAlgebra_equiv_brstCorner hΨ h (by rw [h0, h1]; simp) (N 0) (N 1) (N 2)
  obtain ⟨f', hf'⟩ := exists_YAlgebra_equiv_brstCorner hΨ' h' e' (N (π 0)) (N (π 1)) (N (π 2))
  obtain ⟨g, hg⟩ := exists_triality_corner h (by rw [h0, h1]; exact linearIndependent_of_irrational hΨ) N π h'
  refine ⟨(f.symm.trans g.symm).trans f', ?_⟩
  change f' (g.symm (f.symm _)) = _
  rw [← hf, VertexAlgEquiv.symm_apply_apply, ← hf']
  refine congrArg f' ?_
  have h2 := congrArg g.symm (hg 1)
  rw [VertexAlgEquiv.symm_apply_apply] at h2
  exact h2.symm

/-- **Triality with the conformal vectors**: for irrational `Ψ` and all `L`, `M`, `N` there is an isomorphism from
`Y_{L,M,N}[Ψ]` to `Y_{M,L,N}[1/Ψ]`, defined by Drinfeld–Sokolov and BRST reduction, that maps the conformal vector to
the conformal vector. -/
theorem exists_brstCorner_equiv_inv (L M N : ℕ) :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      g (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega =
        (brstVirasoro M L N (inv_ne_zero (ne_zero_of_irrational hΨ))
          (inv_ne_one.mpr (ne_one_of_irrational hΨ))).omega := by
  obtain ⟨ε, h, h0, h1, -⟩ := exists_epsilon hΨ
  refine exists_brstCorner_equiv_perm hΨ h h0 h1 ![L, M, N] (Equiv.swap 0 1) (Ψ' := Ψ⁻¹)
    (fun q hq => hΨ q⁻¹ (by rw [map_inv₀, hq, inv_inv])) ?_ ?_
  · change (ε 1 : K) + ε 0 + ε 2 = 0
    rw [← h]; ring
  · change Ψ⁻¹ = -(ε 0 : K) / ε 1
    rw [h0, h1, neg_div_neg_eq, one_div]

/-- For irrational `Ψ` and all `L`, `M`, `N` there is an isomorphism from `Y_{L,M,N}[Ψ]` to `Y_{L,N,M}[1-Ψ]`, defined by
Drinfeld–Sokolov and BRST reduction, that maps the conformal vector to the conformal vector. -/
theorem exists_brstCorner_equiv_one_sub (L M N : ℕ) :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L N M (1 - Ψ)).carrier,
      g (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega =
        (brstVirasoro L N M (ne_zero_of_irrational (one_sub_irrational hΨ))
          (ne_one_of_irrational (one_sub_irrational hΨ))).omega := by
  obtain ⟨ε, h, h0, h1, h2⟩ := exists_epsilon hΨ
  refine exists_brstCorner_equiv_perm hΨ h h0 h1 ![L, M, N] (Equiv.swap 1 2) (Ψ' := 1 - Ψ) (one_sub_irrational hΨ) ?_ ?_
  · change (ε 0 : K) + ε 2 + ε 1 = 0
    rw [← h]; ring
  · change 1 - Ψ = -(ε 2 : K) / ε 0
    rw [h0, h2]; ring

/-- **Triality**: for irrational `Ψ` and all `L`, `M`, `N` the algebras `Y_{L,M,N}[Ψ]` and `Y_{M,L,N}[1/Ψ]`, defined by
Drinfeld–Sokolov and BRST reduction, are isomorphic. -/
theorem nonempty_brstCorner_equiv_inv (L M N : ℕ) :
    Nonempty (VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier) :=
  (exists_brstCorner_equiv_inv hΨ L M N).nonempty

/-- For irrational `Ψ` and all `L`, `M`, `N` the algebras `Y_{L,M,N}[Ψ]` and `Y_{L,N,M}[1-Ψ]`, defined by
Drinfeld–Sokolov and BRST reduction, are isomorphic. For `M ≠ N` this is clear from the definition. For `M = N` the
exchange of the two affine algebras is an isomorphism; it maps `J` to `-J`. -/
theorem nonempty_brstCorner_equiv_one_sub (L M N : ℕ) :
    Nonempty (VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L N M (1 - Ψ)).carrier) :=
  (exists_brstCorner_equiv_one_sub hΨ L M N).nonempty

end Triality

end W1Infinity.BRST
