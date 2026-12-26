import Juggler.Descent

namespace Juggler.Block001

private theorem checked1 : oddBlock 11 8193 = true := by decide +kernel
private theorem checked2 : oddBlock 11 10241 = true := by decide +kernel
private theorem checked3 : oddBlock 11 12289 = true := by decide +kernel
private theorem checked4 : oddBlock 11 14337 = true := by decide +kernel

theorem covered (i : Nat) (lo : 8193 ≤ i) (hi : i < 16385) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 12289
  ·
    by_cases cut1_2 : i < 10241
    ·
      exact oddBlockSound 11 8193 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 10241 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 14337
    ·
      exact oddBlockSound 11 12289 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 14337 checked4 i (by omega) (by omega)

end Juggler.Block001
