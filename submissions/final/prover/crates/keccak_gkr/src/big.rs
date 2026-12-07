//! lvm6 (`early-release`): a witness's round states (the data tree's: 1.22 GiB at P17S's 2^18 blocks) are handed,
//! when the witness is dropped, to the release hook the prover may install (`primitives::release`) instead of being
//! freed: the prover returns those pages to the kernel on a helper thread while it proves the rest of the step, so
//! the process's exit (whose teardown is timed) has fewer pages to tear down.

pub use primitives::release::{Release, set_release};

/// A witness's words: a `Vec`, given to the release hook (if any) when dropped.
pub(crate) struct Words(Vec<u64>);

impl Words {
    /// # Safety
    /// As `primitives::uninit_vec`: the caller writes every word before reading it.
    pub(crate) unsafe fn uninit(len: usize) -> Self {
        // SAFETY: forwarded
        Words(unsafe { primitives::uninit_vec(len) })
    }
}

impl std::ops::Deref for Words {
    type Target = [u64];
    fn deref(&self) -> &[u64] {
        &self.0
    }
}

impl std::ops::DerefMut for Words {
    fn deref_mut(&mut self) -> &mut [u64] {
        &mut self.0
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        primitives::release::give(std::mem::take(&mut self.0));
    }
}
