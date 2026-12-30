module

public import VertexAlgebraTools.BRST.OddCharge
public import VertexAlgebraTools.LeadingTerms.GeneratorHomotopies
public import VertexAlgebraTools.WeylModules.Sublists

import Mathlib.Algebra.CharP.Algebra

/-!
# Odd vectors whose zero mode eliminates generators

Let `D₁` be a sublist of the list `D` of operator products along an injective map `j` of the generators (`IsSublist`).
Let `d` be an odd vector of `Voa D` with `d₍₀₎d = 0`, so that the zero mode of `d` is a differential. This file shows
that the cohomology of this differential is `Voa D₁`, if the differential is linear on the generators and removes
exactly the generators outside of the sublist.

* `AddHomotopy.isZeroModeCohomology`: **the zero mode of an odd vector `d` that eliminates the generators outside of the
  sublist.** Let the zero mode `d₍₀₎` be given on the generators by a linear map with a homotopy that is one on the
  generators outside of the image of `j`, and let it vanish on the generators `j(a)`. Then the homomorphism
  `Voa D₁ → Voa D` and `d` satisfy `IsZeroModeCohomology`: every vector `x` with `d₍₀₎x = 0` is the sum of the image of
  a vector `u` and of a vector `d₍₀₎y`, and `u` is unique.
* `AddHomotopy.isZeroModeCohomology_extend`: the version for lists with letters and a vector `d` without letters. The
  differential eliminates also some of the letters.
* `IsZeroModeCohomology.mem_weyl`: let the homomorphism for lists with letters and a vector `d` without letters satisfy
  `IsZeroModeCohomology`. Then the elements of the Weyl module reduce to elements of the Weyl module.

*Proof.* The first statement is the theorem on the elimination of generators (`EliminationData.isZeroModeCohomology`).
For the second one takes the sum of the homotopies on the generators and on the letters. For the third statement let
`x = f(u) + d₍₀₎y` be an element of the Weyl module. The Weyl module is the space of the vectors with one letter that
are annihilated by the shift of the letters (`mem_weyl_iff`). Both operators commute with `f` and with `d₍₀₎`, because
`d` contains no letters. So `x` reduces also to the image of `u` under the operator that counts the letters, and the
zero vector reduces to the shift of `u`. The uniqueness gives the statement.

*Source.* Compare Lemma 3.4(a) of V. Kac and M. Wakimoto, arXiv:math-ph/0304011: the cohomology of the universal
enveloping vertex algebra of a Lie conformal superalgebra `R` with a differential is the enveloping vertex algebra of
`H(R)`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

variable {K G G₁ J J₁ : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁} {j : G₁ → G}

/-- **An odd vector whose zero mode eliminates generators.** Let the lists `D` and `D₁` satisfy skew-symmetry and the
Jacobi identity, let `D₁` be a sublist of `D` along an injective map `j` of the generators, and let `d` be an odd vector
of `Voa D` with `d₍₀₎d = 0`. Suppose that the zero mode of `d` is given on the generators by the differential of a
homotopy that eliminates the generators in a set `A`, and that `A` is the complement of the image of `j`. If the zero
mode vanishes on the generators `j(a)`, then every vector `x` with `d₍₀₎x = 0` is the sum of the image of a vector `u`
of `Voa D₁` and of a vector `d₍₀₎y`, and `u` is unique. -/
theorem AddHomotopy.isZeroModeCohomology {A : G → Prop} (H : AddHomotopy K D.par A) (h : IsLie D) (h₁ : IsLie D₁)
    (S : IsSublist D₁ D j) (hj : Function.Injective j) (hA : ∀ b, A b ↔ b ∉ Set.range j) {d : D.Voa}
    (hd : proj (𝕜 := K) Parity.odd d = d) (hdd : prod (𝕜 := K) 0 d d = 0)
    (hQ : ∀ a, prod (𝕜 := K) 0 d (Voa.gen D a) = Finsupp.linearCombination K (Voa.gen D) (H.d a))
    (h0 : ∀ a, H.d (j a) = 0) : IsZeroModeCohomology S.hom d := by
  have : CharZero K := algebraRat.charZero K
  have hz : ∀ v, prod (𝕜 := K) 0 d (S.hom v) = 0 := fun v => by
    refine Voa.linearMap_ext (f := prod (𝕜 := K) 0 d ∘ₗ S.hom.toLinearMap) (g := 0) ?_ (fun a m v _ hv => ?_) v
    · change prod (𝕜 := K) 0 d (S.hom (vac (𝕜 := K))) = 0
      rw [VertexAlgHom.map_vac, prod_vac_nonneg _ _ le_rfl]
    · have hv' : prod (𝕜 := K) 0 d (S.hom v) = 0 := hv
      change prod (𝕜 := K) 0 d (S.hom (Voa.op _ a m v)) = 0
      rw [S.hom_op, ← Voa.prod_gen, prod_zero_deriv (𝕜 := K) _ m hd (Voa.gen_homog D (j a)), hv', hQ, h0, map_zero,
        map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  have hsq : ∀ v, prod (𝕜 := K) 0 d (prod (𝕜 := K) 0 d v) = 0 := fun v => by
    have e := prod_zero_deriv (𝕜 := K) v 0 hd hd
    rw [hdd, map_zero, LinearMap.zero_apply, zero_add, Parity.koszulSign_odd_odd, neg_smul, one_smul,
      eq_neg_iff_add_eq_zero, ← two_smul K] at e
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  refine LinearOPE.EliminationData.isZeroModeCohomology (d := d)
    { r := fun _ => 1
      j := j
      H := H.toLetterHomotopy
      lie := h
      lie₁ := h₁
      rank := ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩
      rank₁ := ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩
      j_inj := hj
      par := fun a => (S.par a).symm
      lead := fun a => by rw [S.hom_gen, sub_self]; exact zero_mem _
      der := ⟨prod_vac_nonneg _ _ le_rfl, fun a m v => by
        rw [← Voa.prod_gen, ← Voa.prod_gen]
        exact prod_zero_deriv (𝕜 := K) v m hd (Voa.gen_homog D a)⟩
      sq := hsq
      lead_Q := fun a => by
        rw [hQ, show Finsupp.linearCombination K (Voa.gen D) (H.d a) - Finsupp.linearCombination K (Voa.gen D)
          (H.toLetterHomotopy.d a) = 0 from sub_self _]
        exact zero_mem _
      n_zero := fun a => H.n_of_not (j a) fun h => (hA _).mp h ⟨a, rfl⟩
      n_one := fun b hb => H.n_of b ((hA b).mpr hb)
      range := fun v => ⟨0, by rw [hz, map_zero]⟩ } hd hz

variable {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J₁} {i : J₁ → J}

/-- **An odd vector whose zero mode eliminates generators and letters.** Let the lists `D` and `D₁` and the odd vector
`d` of `Voa D` satisfy the hypotheses of `AddHomotopy.isZeroModeCohomology`, and let `D₁` with the letters of `ρ₁` be a
sublist of `D` with the letters of `ρ`, along the injective maps `j` of the generators and `i` of the letters. Suppose
that the zero mode of `d` is given on the letters by the differential of a homotopy that eliminates the letters outside
of the image of `i`, and that it vanishes on the letters `i(m)`. Then the homomorphism of the lists with letters and the
vector `d` satisfy `IsZeroModeCohomology`. -/
theorem AddHomotopy.isZeroModeCohomology_extend {A : G → Prop} {B : J → Prop} (H : AddHomotopy K D.par A)
    (H' : AddHomotopy K ρ.par B) (h : IsLie D) (h₁ : IsLie D₁)
    (S : IsSublist (D₁.extend ρ₁) (D.extend ρ) (Sum.map j i)) (hj : Function.Injective j) (hi : Function.Injective i)
    (hA : ∀ b, A b ↔ b ∉ Set.range j) (hB : ∀ m, B m ↔ m ∉ Set.range i) {d : D.Voa}
    (hd : proj (𝕜 := K) Parity.odd d = d) (hdd : prod (𝕜 := K) 0 d d = 0)
    (hQ : ∀ a, prod (𝕜 := K) 0 d (Voa.gen D a) = Finsupp.linearCombination K (Voa.gen D) (H.d a))
    (h0 : ∀ a, H.d (j a) = 0)
    (hQ' : ∀ m, prod (𝕜 := K) 0 (extendHom ρ d) (letterVec ρ m) = letterMap ρ (H'.d m)) (h0' : ∀ m, H'.d (i m) = 0) :
    IsZeroModeCohomology S.hom (extendHom ρ d) := by
  refine (H.sum H').isZeroModeCohomology (h.extend ρ) (h₁.extend ρ₁) S (hj.sumMap hi) ?_
    (by rw [← VertexAlgHom.map_proj, hd]) (by rw [← VertexAlgHom.map_prod, hdd, map_zero]) ?_ ?_
  · rintro (b | m)
    · refine (hA b).trans (not_congr ⟨fun ⟨a, ha⟩ => ⟨.inl a, congrArg Sum.inl ha⟩, ?_⟩)
      rintro ⟨a | a, ha⟩
      · exact ⟨a, Sum.inl_injective ha⟩
      · exact absurd ha Sum.inr_ne_inl
    · refine (hB m).trans (not_congr ⟨fun ⟨a, ha⟩ => ⟨.inr a, congrArg Sum.inr ha⟩, ?_⟩)
      rintro ⟨a | a, ha⟩
      · exact absurd ha Sum.inl_ne_inr
      · exact ⟨a, Sum.inr_injective ha⟩
  · rintro (a | m)
    · rw [← extendHom_gen, ← VertexAlgHom.map_prod, hQ, extendHom_linComb]
      rfl
    · refine (hQ' m).trans ?_
      change letterMap ρ (H'.d m) = Finsupp.linearCombination K (Voa.gen (D.extend ρ)) ((H'.d m).mapDomain .inr)
      rw [Finsupp.linearCombination_mapDomain]
      rfl
  · rintro (a | m)
    · exact (congrArg (Finsupp.mapDomain _) (h0 a)).trans Finsupp.mapDomain_zero
    · exact (congrArg (Finsupp.mapDomain _) (h0' m)).trans Finsupp.mapDomain_zero

variable {S : IsSublist (D₁.extend ρ₁) (D.extend ρ) (Sum.map j i)}

/-- **The elements of the Weyl module reduce to elements of the Weyl module**: let the homomorphism of a sublist with
letters and a vector `d` without letters satisfy `IsZeroModeCohomology`. If an element of the Weyl module of `ρ` reduces
to `u`, then `u` belongs to the Weyl module of `ρ₁`. -/
theorem _root_.VertexAlgebraTools.IsZeroModeCohomology.mem_weyl {d : D.Voa}
    (h : IsZeroModeCohomology S.hom (extendHom ρ d))
    {x : (D.extend ρ).Voa} {u : (D₁.extend ρ₁).Voa} (hx : x ∈ weyl ρ) (hu : ReducesModExact S.hom (extendHom ρ d) x u) :
    u ∈ weyl ρ₁ := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨y, hy⟩ := hu
  rw [mem_weyl_iff, oneLetter, letterPart_eq_wtSpace, Weight.mem_wtSpace] at hx ⊢
  constructor
  · -- the operator that counts the letters
    have h1 : (letterWeight ρ).energy (extendHom ρ d) = 0 := by
      have h2 := extendHom_mem_letterPart (ρ := ρ) d
      rw [letterPart_eq_wtSpace, Weight.mem_wtSpace] at h2
      rw [h2, Nat.cast_zero, zero_smul]
    refine h.unique (x := x) ⟨(letterWeight ρ).energy y, ?_⟩ ⟨y, ?_⟩
    · rw [← S.hom_energy_letterWeight]
      have h2 := (letterWeight ρ).energy_prod 0 (extendHom ρ d) y
      rw [h1, map_zero, LinearMap.zero_apply, zero_add, show (letterWeight ρ).scale = 0 from rfl] at h2
      have h3 := hx.1
      rw [Nat.cast_one, one_smul] at h3
      rw [← h3]
      nth_rw 1 [hy]
      rw [map_add, h2]
      simp
    · rw [Nat.cast_one, one_smul]; exact hy
  · -- the shift
    refine h.unique (x := 0) ⟨letterShift ρ y, ?_⟩ ReducesModExact.zero
    rw [S.hom_letterShift, ← letterShift_prod_extendHom, ← map_add, ← hy, hx.2]

end VertexAlgebraTools.LinearOPE
