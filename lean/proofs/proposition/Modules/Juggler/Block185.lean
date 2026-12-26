import Juggler.Descent

namespace Juggler.Block185

private theorem checked1 : oddBlock 11 1515521 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1517569 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1519617 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1521665 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1515521 ≤ i) (hi : i < 1523713) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1519617
  ·
    by_cases cut1_2 : i < 1517569
    ·
      exact oddBlockSound 11 1515521 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1517569 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1521665
    ·
      exact oddBlockSound 11 1519617 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1521665 checked4 i (by omega) (by omega)

end Juggler.Block185
