import Juggler.Descent

namespace Juggler.Block157

private theorem checked1 : oddBlock 11 1286145 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1288193 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1290241 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1292289 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1286145 ≤ i) (hi : i < 1294337) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1290241
  ·
    by_cases cut1_2 : i < 1288193
    ·
      exact oddBlockSound 11 1286145 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1288193 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1292289
    ·
      exact oddBlockSound 11 1290241 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1292289 checked4 i (by omega) (by omega)

end Juggler.Block157
