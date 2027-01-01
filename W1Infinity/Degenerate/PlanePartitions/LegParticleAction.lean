module

public import W1Infinity.Degenerate.PlanePartitions.LegQuotient
public import W1Infinity.Degenerate.PlanePartitions.LegReflection
public import W1Infinity.Boxes.Induction.HighestTransfer

/-!
# The algebra of particles acts on the cyclic space of the conjugate of a module with legs

Let `v` be the highest weight vector of the conjugate of an irreducible module with the three legs `Λ`, at any level.
On the cyclic space of `v` the algebra of M2 branes acts through its image in the operators on functions of
`|Λ 0| + |Λ 1| + |Λ 2|` positions, of which `|Λ i|` have the kind `i` (`BosonParameters.leg_particle_action`). The
operators are those of (2.15) in D. Gaiotto and M. Rapčák, arXiv:2012.04118. In §4.1 the authors expect this and
verify it in several examples. In §4.3 they expect that the cyclic space is a highest weight module of this quotient
of the algebra.

*Proof.* There are bosons with momenta such that the ground vector of their tensor product has this property
(`W1Infinity.Degenerate.PlanePartitions.LegQuotient`). The functions of the two highest weight vectors come from the
same boxes. So every element of the algebra that annihilates the ground vector annihilates `v` as well
(`LegRoute.relations`).
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools BoxSet GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

variable {K : Type*} [Field K] [Algebra ℚ K] (E : BosonParameters K)
  {t : K} {M : Type*} [AddCommGroup M] [Module K M]
  {Λ : Fin 3 → YoungDiagram} {v : M} {ω : ℕ → K}

/-- The shifted action after charge conjugation. -/
noncomputable def conjugateM2 (r s t : K) (M : Type*) [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K r s t) M] :=
  letI := dualModule r s t M
  m2Action r s t M

variable [vmodule : VertexModule K (W1Inf K (E.e 0) (E.e 1) t) M]
  (hab : LinearIndependent ℚ ![E.e 0, E.e 1]) (hM : IsIrreducible K (W1Inf K (E.e 0) (E.e 1) t) M)
  (hv : IsHighestWeight (E.e 0) (E.e 1) t M ω v) (hv0 : v ≠ 0)
  (hω : highestPsi (E.e 0) (E.e 1) t ω = legsSeq (E.e 0) (E.e 1) t Λ)

include vmodule hab hM hv hv0 hω

/-- Every relation on the stack ground state passes to the conjugated simple highest line. -/
theorem LegRoute.relations {N : Box} {A : Assignment} {L : List Assignment}
    (R : LegRoute Λ N (A :: L)) (hN : N ∉ (legs Λ).boxes) :
    let X := E.stack (E.factor A.kind A.particles) L
    ∀ d, m2Action (E.e 0) (E.e 1) (E.total (E.level A.kind) L) X.carrier d X.vector = 0 →
      (conjugateM2 (E.e 0) (E.e 1) t M) d v = 0 := by
  obtain ⟨P, Z, hD, hp, hz⟩ := R.divisor E hN
  have hd := LegRoute.ordinary (E := E) hab hD t
  rw [← hω] at hd
  obtain ⟨η, hu, hq⟩ := hv.exists_dualModule_hasDivisor hv0 hd
  obtain ⟨hx, θ, hw, hl⟩ := E.stack_pairs A L
  have hi := isIrreducible_dualModule_iff.mpr hM
  let := dualModule (E.e 0) (E.e 1) t M
  dsimp only
  intro d hd
  exact hw.transfer (sigma₃_ne_zero_of_independent hab) hx (R.reflected (E := E) hp hz hl) hu hv0 hq hi d hd

/-- **The algebra of M2 branes acts on the cyclic space of `v` in the conjugate module through the algebra of
particles**: through its image in the operators on Laurent series in `|Λ 0| + |Λ 1| + |Λ 2|` positions, of which
`|Λ i|` have the kind `i`. The level and the three diagrams are arbitrary. -/
theorem BosonParameters.leg_particle_action :
    ∃ l : List (Fin 3), (∀ i, l.count i = (Λ i).card) ∧
      let f := particleHom (l.map E.line)
      let U := cyclicSubspace (conjugateM2 (E.e 0) (E.e 1) t M) v
      ∃ ρ : f.range →ₐ[K] Module.End K U, ∀ d (x : U),
        (ρ (f.rangeRestrict d) x).val = (conjugateM2 (E.e 0) (E.e 1) t M) d x.val := by
  let m := Finset.univ.sup fun i => (Λ i).rowLen 0
  let N : Box := fun _ => m+1
  have hn : N ≠ 0 := fun e => Nat.succ_ne_zero m (congrFun e 0)
  have hN : N ∉ (legs Λ).boxes := by
    rintro ⟨i, hi⟩
    have he : (Λ i).rowLen 0 ≤ m := Finset.le_sup (f := fun j => (Λ j).rowLen 0) (Finset.mem_univ i)
    have h := (YoungDiagram.mem_iff_lt_rowLen.mp hi).trans_le ((Λ i).rowLen_anti 0 _ zero_le)
    exact not_lt_of_ge (he.trans (Nat.le_succ _)) h
  obtain ⟨A, L, R, _, hp, he, _⟩ := E.leg_quotient hab hn hN
  refine ⟨_, hp, cyclicSubspace.factor (conjugateM2 (E.e 0) (E.e 1) t M) v _ ?_⟩
  intro d hd
  apply R.relations E hab hM hv hv0 hω hN d
  apply EndpointProduct.annihilates (E.product he)
  apply (PointSpace.kernel_iff _ _ _).mpr
  rw [E.lines_kinds]
  exact hd

end W1Infinity.Degenerate
