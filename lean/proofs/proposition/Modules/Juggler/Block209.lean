import Juggler.Descent

namespace Juggler.Block209

private theorem checked1 : oddBlock 11 1712129 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1714177 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1716225 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1718273 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1712129 ≤ i) (hi : i < 1720321) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1716225
  ·
    by_cases cut1_2 : i < 1714177
    ·
      exact oddBlockSound 11 1712129 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1714177 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1718273
    ·
      exact oddBlockSound 11 1716225 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1718273 checked4 i (by omega) (by omega)

end Juggler.Block209
