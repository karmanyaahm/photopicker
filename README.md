# photopicker

my friend [@arnav-joshi](https://github.com/arnav-joshi) asked me to pick my 10 favorite photos of college, so i vibecoded a tool to filter through 856 photos that were contenders

It runs on your own computer and opens a dashboard in your browser. Your photos are never uploaded, changed or copied.

## Run it

```bash
git clone https://github.com/karmanyaahm/photopicker
cd photopicker
nix run . -- /path/to/photos
```

Without nix, you need Python 3.10+, Pillow, and ffmpeg for videos. HEIC photos also need pillow-heif.

```bash
python3 photopicker.py /path/to/photos
```

## Ways to get 10

Each button makes a new set of 10 in date order. Every set is kept.

| Mode | What it does |
| --- | --- |
| Totally random | Every photo has the same chance. |
| Chronological fair | Splits the timeline into 10 slices with equal numbers of photos and takes one from each. |
| One per event | Like chronological fair, but over events, with at most one photo from each. Three hours without a photo starts a new event. If there are fewer than 10 events, some give a second photo. |
| Equal time | One per equally long stretch of time, so quiet weeks count as much as busy ones. |
| Category quotas | You sort photos into categories and set how many come from each. |
| Face-off | You choose between two photos at a time until there is a top 10, or however many you want. |

**Collapse bursts** works with every mode. Photos taken within 5 seconds of each other then share one chance.

Dates come from the photo itself, including its timezone, or from the file name. Modification dates are ignored, since copying files changes them. Files with no other date are marked "No date" and are left out of the three timeline modes: chronological fair, one per event and equal time.

## Other things it does

- **Lock** a photo to keep it as one of your final picks. New sets then only use other photos, so you keep seeing new ones. The face-off fills the spots that are left. You want 10 by default, and can change that at the top right.
- **Download** your locked photos as a zip. Photos are the original files. A video frame is saved at full size, and a video without picked frames as its grid of 4, both with the video's date, camera and location. That means the zip can show where things were taken.
- **Star** a photo as a note to yourself. It doesn't affect the sets.
- **Scroll** over a photo to swap it for other photos or videos taken up to 30 minutes before or after. The original is remembered, and each set keeps its own swaps.
- **Ban** a photo to leave it out of every new set and the face-off. The file isn't deleted, and you can bring it back from the banned list in All photos.
- **Videos** show as a grid of 4 frames, one from each quarter. Pick any frames you like and each one counts as its own photo.

## What it saves

Your sets and choices go in `data/` and small JPEG thumbnails in `cache/`, both next to the code and ignored by git. The dashboard shows the size of the cache. You can delete `cache/` at any time.

If you use `nix run github:karmanyaahm/photopicker` without cloning, they go in `photopicker-data/` in the current folder.
