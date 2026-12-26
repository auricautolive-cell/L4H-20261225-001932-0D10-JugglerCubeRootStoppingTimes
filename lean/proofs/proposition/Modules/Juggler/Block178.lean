import Juggler.Descent

namespace Juggler.Block178

private theorem checked1 : oddBlock 11 1458177 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1460225 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1462273 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1464321 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1458177 ≤ i) (hi : i < 1466369) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1462273
  ·
    by_cases cut1_2 : i < 1460225
    ·
      exact oddBlockSound 11 1458177 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1460225 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1464321
    ·
      exact oddBlockSound 11 1462273 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1464321 checked4 i (by omega) (by omega)

end Juggler.Block178
