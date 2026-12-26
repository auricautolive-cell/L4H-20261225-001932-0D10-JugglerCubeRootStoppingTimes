import Juggler.Descent

namespace Juggler.Block037

private theorem checked1 : oddBlock 11 303105 = true := by decide +kernel
private theorem checked2 : oddBlock 11 305153 = true := by decide +kernel
private theorem checked3 : oddBlock 11 307201 = true := by decide +kernel
private theorem checked4 : oddBlock 11 309249 = true := by decide +kernel

theorem covered (i : Nat) (lo : 303105 ≤ i) (hi : i < 311297) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 307201
  ·
    by_cases cut1_2 : i < 305153
    ·
      exact oddBlockSound 11 303105 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 305153 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 309249
    ·
      exact oddBlockSound 11 307201 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 309249 checked4 i (by omega) (by omega)

end Juggler.Block037
