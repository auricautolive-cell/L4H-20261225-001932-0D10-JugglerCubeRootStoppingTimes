import Juggler.Descent

namespace Juggler.Block142

private theorem checked1 : oddBlock 11 1163265 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1165313 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1167361 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1169409 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1163265 ≤ i) (hi : i < 1171457) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1167361
  ·
    by_cases cut1_2 : i < 1165313
    ·
      exact oddBlockSound 11 1163265 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1165313 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1169409
    ·
      exact oddBlockSound 11 1167361 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1169409 checked4 i (by omega) (by omega)

end Juggler.Block142
