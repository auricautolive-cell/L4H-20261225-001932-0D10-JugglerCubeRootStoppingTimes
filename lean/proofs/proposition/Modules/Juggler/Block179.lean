import Juggler.Descent

namespace Juggler.Block179

private theorem checked1 : oddBlock 11 1466369 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1468417 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1470465 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1472513 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1466369 ≤ i) (hi : i < 1474561) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1470465
  ·
    by_cases cut1_2 : i < 1468417
    ·
      exact oddBlockSound 11 1466369 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1468417 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1472513
    ·
      exact oddBlockSound 11 1470465 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1472513 checked4 i (by omega) (by omega)

end Juggler.Block179
