import Juggler.Descent

namespace Juggler.Block184

private theorem checked1 : oddBlock 11 1507329 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1509377 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1511425 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1513473 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1507329 ≤ i) (hi : i < 1515521) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1511425
  ·
    by_cases cut1_2 : i < 1509377
    ·
      exact oddBlockSound 11 1507329 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1509377 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1513473
    ·
      exact oddBlockSound 11 1511425 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1513473 checked4 i (by omega) (by omega)

end Juggler.Block184
