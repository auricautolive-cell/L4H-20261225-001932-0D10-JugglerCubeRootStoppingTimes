import Juggler.Descent

namespace Juggler.Block365

private theorem checked1 : oddBlock 11 2990081 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2992129 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2994177 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2996225 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2990081 ≤ i) (hi : i < 2998273) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2994177
  ·
    by_cases cut1_2 : i < 2992129
    ·
      exact oddBlockSound 11 2990081 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2992129 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2996225
    ·
      exact oddBlockSound 11 2994177 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2996225 checked4 i (by omega) (by omega)

end Juggler.Block365
