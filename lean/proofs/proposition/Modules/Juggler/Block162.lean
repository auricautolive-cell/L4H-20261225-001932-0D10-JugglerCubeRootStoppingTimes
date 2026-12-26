import Juggler.Descent

namespace Juggler.Block162

private theorem checked1 : oddBlock 11 1327105 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1329153 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1331201 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1333249 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1327105 ≤ i) (hi : i < 1335297) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1331201
  ·
    by_cases cut1_2 : i < 1329153
    ·
      exact oddBlockSound 11 1327105 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1329153 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1333249
    ·
      exact oddBlockSound 11 1331201 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1333249 checked4 i (by omega) (by omega)

end Juggler.Block162
