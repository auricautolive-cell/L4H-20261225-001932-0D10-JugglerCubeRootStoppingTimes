import Juggler.Descent

namespace Juggler.Block403

private theorem checked1 : oddBlock 11 3301377 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3303425 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3305473 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3307521 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3301377 ≤ i) (hi : i < 3309569) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3305473
  ·
    by_cases cut1_2 : i < 3303425
    ·
      exact oddBlockSound 11 3301377 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3303425 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3307521
    ·
      exact oddBlockSound 11 3305473 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3307521 checked4 i (by omega) (by omega)

end Juggler.Block403
