import Juggler.Descent

namespace Juggler.Block159

private theorem checked1 : oddBlock 11 1302529 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1304577 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1306625 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1308673 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1302529 ≤ i) (hi : i < 1310721) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1306625
  ·
    by_cases cut1_2 : i < 1304577
    ·
      exact oddBlockSound 11 1302529 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1304577 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1308673
    ·
      exact oddBlockSound 11 1306625 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1308673 checked4 i (by omega) (by omega)

end Juggler.Block159
