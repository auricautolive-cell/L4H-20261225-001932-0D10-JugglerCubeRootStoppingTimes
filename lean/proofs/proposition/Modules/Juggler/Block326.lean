import Juggler.Descent

namespace Juggler.Block326

private theorem checked1 : oddBlock 11 2670593 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2672641 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2674689 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2676737 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2670593 ≤ i) (hi : i < 2678785) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2674689
  ·
    by_cases cut1_2 : i < 2672641
    ·
      exact oddBlockSound 11 2670593 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2672641 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2676737
    ·
      exact oddBlockSound 11 2674689 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2676737 checked4 i (by omega) (by omega)

end Juggler.Block326
