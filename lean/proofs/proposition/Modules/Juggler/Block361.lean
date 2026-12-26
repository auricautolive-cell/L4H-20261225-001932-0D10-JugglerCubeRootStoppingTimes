import Juggler.Descent

namespace Juggler.Block361

private theorem checked1 : oddBlock 11 2957313 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2959361 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2961409 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2963457 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2957313 ≤ i) (hi : i < 2965505) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2961409
  ·
    by_cases cut1_2 : i < 2959361
    ·
      exact oddBlockSound 11 2957313 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2959361 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2963457
    ·
      exact oddBlockSound 11 2961409 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2963457 checked4 i (by omega) (by omega)

end Juggler.Block361
