#pragma once

#ifdef QROM_OT_SENDER_PROFILE
#include <chrono>

namespace qrom_ot::sender_profile {
using Clock = std::chrono::steady_clock;
struct Timings {
    Clock::duration matrices{}, keys{}, encryption{}, products{};
    Clock::duration addresses{}, key_expansion{}, key_decode{}, transcript{}, check_maps{}, check_tags{}, pads{};
};
inline thread_local Timings times;
struct Timer {
    Clock::duration& total;
    Clock::time_point start = Clock::now();
    ~Timer() { total += Clock::now() - start; }
};
}
#define QROM_SENDER_TIMER(field) ::qrom_ot::sender_profile::Timer timer_##field{::qrom_ot::sender_profile::times.field}
#else
#define QROM_SENDER_TIMER(field) ((void)0)
#endif
