import Juggler.Descent

namespace Juggler.Block297

private theorem checked1 : oddBlock 11 2433025 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2435073 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2437121 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2439169 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2433025 ≤ i) (hi : i < 2441217) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2437121
  ·
    by_cases cut1_2 : i < 2435073
    ·
      exact oddBlockSound 11 2433025 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2435073 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2439169
    ·
      exact oddBlockSound 11 2437121 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2439169 checked4 i (by omega) (by omega)

end Juggler.Block297
