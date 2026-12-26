import Juggler.Descent

namespace Juggler.Block169

private theorem checked1 : oddBlock 11 1384449 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1386497 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1388545 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1390593 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1384449 ≤ i) (hi : i < 1392641) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1388545
  ·
    by_cases cut1_2 : i < 1386497
    ·
      exact oddBlockSound 11 1384449 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1386497 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1390593
    ·
      exact oddBlockSound 11 1388545 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1390593 checked4 i (by omega) (by omega)

end Juggler.Block169
